use crate::interner::{IStr, Proposed, interner, res, sym};
use crate::manifest::{CertifiedReader, Manifest};
use crate::prepared::{self, Fields};
use rayon::prelude::*;
use std::{
    fs::File,
    io::{self, BufRead, BufReader, Read},
    path::Path,
};

trait Column: Copy {
    const TYPE: &'static str;
    fn from_prepared(input: &mut Fields<'_>) -> io::Result<Self>;
    fn parse<'a>(text: &'a str, intern: &mut dyn FnMut(&'a str) -> IStr) -> io::Result<Self>;
    fn remap(&mut self, _base: usize, _codes: &[IStr]) {}
}

impl Column for IStr {
    const TYPE: &'static str = "string";
    #[inline]
    fn from_prepared(input: &mut Fields<'_>) -> io::Result<Self> {
        input.symbol()
    }
    fn parse<'a>(text: &'a str, intern: &mut dyn FnMut(&'a str) -> IStr) -> io::Result<Self> {
        Ok(intern(text))
    }
    fn remap(&mut self, base: usize, codes: &[IStr]) {
        if self.code() as usize >= base {
            *self = codes[self.code() as usize - base];
        }
    }
}

// Full DOOP represents symbols as u32 and Soufflé numbers as i64.
impl Column for u32 {
    const TYPE: &'static str = "string";
    #[inline]
    fn from_prepared(input: &mut Fields<'_>) -> io::Result<Self> {
        Ok(input.symbol()?.code())
    }
    fn parse<'a>(text: &'a str, intern: &mut dyn FnMut(&'a str) -> IStr) -> io::Result<Self> {
        Ok(intern(text).code())
    }
    fn remap(&mut self, base: usize, codes: &[IStr]) {
        if *self as usize >= base {
            *self = codes[*self as usize - base].code();
        }
    }
}

macro_rules! number {
    ($ty:ident) => {
        impl Column for $ty {
            const TYPE: &'static str = stringify!($ty);
            #[inline]
            fn from_prepared(input: &mut Fields<'_>) -> io::Result<Self> {
                input.$ty()
            }
            fn parse<'a>(text: &'a str, _: &mut dyn FnMut(&'a str) -> IStr) -> io::Result<Self> {
                text.parse()
                    .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))
            }
        }
    };
}
number!(i32);
number!(i64);

pub trait Row: Copy + Ord + Send {
    const TYPES: &'static [&'static str];
    fn from_prepared(input: &mut Fields<'_>) -> io::Result<Self>;
    fn decode<'a>(line: &'a str, intern: &mut dyn FnMut(&'a str) -> IStr) -> io::Result<Self>;
    fn remap(&mut self, base: usize, codes: &[IStr]);

    #[cfg(test)]
    fn parse(line: &str) -> io::Result<Self> {
        Self::decode(line, &mut sym)
    }
}

macro_rules! tuple_row {
    ($($column:ident:$index:tt),+) => {
        impl<$($column: Column + Ord + Send),+> Row for ($($column,)+) {
            const TYPES: &'static [&'static str] = &[$($column::TYPE),+];
            fn from_prepared(input: &mut Fields<'_>) -> io::Result<Self> {
                Ok(($($column::from_prepared(input)?,)+))
            }
            fn decode<'a>(line: &'a str, intern: &mut dyn FnMut(&'a str) -> IStr) -> io::Result<Self> {
                let mut fields = split_ascii(line, b'\t');
                let row = ($($column::parse(fields.next().ok_or_else(||
                    io::Error::new(io::ErrorKind::InvalidData, "too few columns"))?, intern)?,)+);
                if fields.next().is_some() {
                    return Err(io::Error::new(io::ErrorKind::InvalidData, "too many columns"));
                }
                Ok(row)
            }
            fn remap(&mut self, base: usize, codes: &[IStr]) {
                $(self.$index.remap(base, codes);)+
            }
        }
    };
}
tuple_row!(A:0);
tuple_row!(A:0, B:1);
tuple_row!(A:0, B:1, C:2);
tuple_row!(A:0, B:1, C:2, D:3);
tuple_row!(A:0, B:1, C:2, D:3, E:4);
tuple_row!(A:0, B:1, C:2, D:3, E:4, F:5);
tuple_row!(A:0, B:1, C:2, D:3, E:4, F:5, G:6);
tuple_row!(A:0, B:1, C:2, D:3, E:4, F:5, G:6, H:7);
tuple_row!(A:0, B:1, C:2, D:3, E:4, F:5, G:6, H:7, I:8);

const WINDOW: usize = 4 << 20;
const CHUNK: usize = 64 << 10;

const PARALLEL_SORT_ROWS: usize = 32 * 1024;

#[derive(Clone, Copy)]
pub(crate) enum Input<'a> {
    Micro(&'a Manifest),
    MicroGpu,
    Full,
}

impl Input<'_> {
    fn parallel(self) -> bool {
        // Sequential micro CPU controls must not start a worker pool.
        !matches!(self, Self::Micro(_)) || rayon::current_thread_index().is_some()
    }
}

pub(crate) fn load<T: Row>(
    path: &Path,
    input: Input<'_>,
    prepared: Option<&mut prepared::Reader>,
) -> io::Result<Vec<T>> {
    let full = matches!(input, Input::Full);
    if let Some(reader) = prepared {
        return reader.load(path, full, input.parallel());
    }
    let file = match File::open(path) {
        Ok(file) => file,
        // Only the micro benchmark treats omitted relations as empty.
        Err(e) if !full && e.kind() == io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(e) => return Err(io::Error::new(e.kind(), format!("{}: {e}", path.display()))),
    };
    let hash = match input {
        Input::Micro(manifest) => {
            let projection = [0, 1, 2, 3, 4, 5, 6];
            manifest.expected_hash(path, T::TYPES, &projection[..T::TYPES.len()])
        }
        // Device admission enforces the set boundary even without certificates.
        Input::MicroGpu | Input::Full => None,
    };
    read_rows(path, file, hash, input)
}

/// Read a mandatory full-DOOP input. Unlike the micro benchmark, CR is data.
/// Consume files in symbol-plan order, then call `finish` before evaluating rules.
pub struct FullInputs<'a> {
    directory: &'a Path,
    reader: Option<prepared::Reader>,
}

impl<'a> FullInputs<'a> {
    pub fn open(directory: &'a Path) -> io::Result<Self> {
        Ok(Self {
            directory,
            reader: prepared::open(directory)?,
        })
    }

    pub fn load<T: Row>(&mut self, filename: &str) -> io::Result<Vec<T>> {
        load(
            &self.directory.join(filename),
            Input::Full,
            self.reader.as_mut(),
        )
    }

    pub fn finish(self) -> io::Result<()> {
        if let Some(reader) = self.reader {
            reader.finish()?;
        }
        Ok(())
    }
}

fn read_rows<T: Row>(
    path: &Path,
    file: File,
    hash: Option<[u8; 32]>,
    input: Input<'_>,
) -> io::Result<Vec<T>> {
    let full = matches!(input, Input::Full);
    let parallel = input.parallel();
    let size = file.metadata()?.len().min(WINDOW as u64) as usize;
    let mut reader = BufReader::new(CertifiedReader::new(file, hash));
    let capacity = size + if size == WINDOW { 8192 } else { 1 };
    let mut current = Vec::with_capacity(capacity);
    let mut next = Vec::new();
    let mut rows = Vec::new();
    let mut more = read_window(&mut reader, &mut current)?;
    while !current.is_empty() {
        if parallel && current.len() >= 2 * CHUNK && rayon::current_num_threads() > 1 {
            if more {
                // One sequential reader owns the certificate and stays at most
                // one window ahead. No channel, new thread, or per-window copy.
                next.clear();
                next.reserve(capacity);
                let (read, parsed) = rayon::join(
                    || read_window(&mut reader, &mut next),
                    || parallel_rows(path, &current, full, &mut rows),
                );
                parsed?; // An earlier malformed row precedes a later I/O error.
                more = read?;
                std::mem::swap(&mut current, &mut next);
                continue;
            }
            parallel_rows(path, &current, full, &mut rows)?;
        } else {
            let mut ids = interner().write().expect("string interner poisoned");
            decode(&current, full, &mut rows, &mut |s| ids.intern(s))
                .map_err(|e| row_error(path, rows.len(), e))?;
        }
        if !more {
            break;
        }
        current.clear();
        more = read_window(&mut reader, &mut current)?;
    }
    // Large micro GPU inputs go straight to packed EDB admission. It checks
    // order and runs device sort/unique on disorder. Tiny sorts cost less
    // here than a GPU launch; full DOOP also needs sets in its host strata.
    let device_sort = matches!(input, Input::MicroGpu) && rows.len() >= PARALLEL_SORT_ROWS;
    if !device_sort && !reader.into_inner().verified() {
        if parallel && rows.len() >= PARALLEL_SORT_ROWS {
            rows.par_sort_unstable();
        } else {
            rows.sort_unstable();
        }
        rows.dedup();
    }
    Ok(rows)
}

// Only complete records cross to the parser, even for a single oversized line.
fn read_window(reader: &mut impl BufRead, bytes: &mut Vec<u8>) -> io::Result<bool> {
    let n = reader.take(WINDOW as u64).read_to_end(bytes)?;
    if n == WINDOW && bytes.last() != Some(&b'\n') {
        reader.read_until(b'\n', bytes)?;
    }
    Ok(n == WINDOW)
}

fn row_error(path: &Path, previous: usize, error: io::Error) -> io::Error {
    io::Error::new(
        error.kind(),
        format!("{}:{}: {error}", path.display(), previous + 1),
    )
}

// Delimiters are one-byte UTF-8 boundaries. Search directly with the same
// vectorized scanner used to partition the input, without decoding chars.
#[inline]
fn split_ascii(mut text: &str, delimiter: u8) -> impl Iterator<Item = &str> {
    let mut done = false;
    std::iter::from_fn(move || {
        if done {
            return None;
        }
        match memchr::memchr(delimiter, text.as_bytes()) {
            Some(i) => {
                let field = &text[..i];
                text = &text[i + 1..];
                Some(field)
            }
            None => {
                done = true;
                Some(text)
            }
        }
    })
}

fn decode<'a, T: Row>(
    bytes: &'a [u8],
    full: bool,
    rows: &mut Vec<T>,
    intern: &mut dyn FnMut(&'a str) -> IStr,
) -> io::Result<()> {
    let text = std::str::from_utf8(bytes);
    // Decode the valid lines first so an earlier field error wins, and the
    // diagnostic for invalid UTF-8 points at the correct row.
    let prefix = match &text {
        Ok(text) => *text,
        Err(e) => {
            let valid = &bytes[..e.valid_up_to()];
            let end = memchr::memrchr(b'\n', valid).map_or(0, |i| i + 1);
            std::str::from_utf8(&valid[..end]).unwrap()
        }
    };
    let mut remaining = prefix;
    while !remaining.is_empty() {
        let line = match memchr::memchr(b'\n', remaining.as_bytes()) {
            Some(i) => {
                let line = &remaining[..i];
                remaining = &remaining[i + 1..];
                line
            }
            None => std::mem::take(&mut remaining),
        };
        let line = if full {
            line
        } else {
            line.strip_suffix('\r').unwrap_or(line)
        };
        rows.push(T::decode(line, intern).map_err(|error| {
            if full && line.split('\t').count() != T::TYPES.len() {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("expected {} columns", T::TYPES.len()),
                )
            } else {
                error
            }
        })?);
    }
    text.map(|_| ())
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))
}

fn parallel_rows<T: Row>(
    path: &Path,
    mut bytes: &[u8],
    full: bool,
    rows: &mut Vec<T>,
) -> io::Result<()> {
    let mut chunks = Vec::new();
    while !bytes.is_empty() {
        let end = bytes
            .get(CHUNK..)
            .and_then(|tail| memchr::memchr(b'\n', tail))
            .map_or(bytes.len(), |i| CHUNK + i + 1);
        chunks.push(&bytes[..end]);
        bytes = &bytes[end..];
    }
    // Indexed collection keeps source order regardless of worker completion.
    // Never hold the dictionary lock across a Rayon scheduling point.
    let parsed: Vec<_> = chunks
        .into_par_iter()
        .map(|chunk| {
            let mut part = Vec::<T>::new();
            let (symbols, result) =
                Proposed::collect(|intern| decode(chunk, full, &mut part, intern));
            (symbols, part, result)
        })
        .collect();
    let mut parts = Vec::with_capacity(parsed.len());
    let mut count = 0;
    {
        let mut ids = interner().write().expect("string interner poisoned");
        for (symbols, part, result) in parsed {
            count += part.len();
            result.map_err(|e| row_error(path, rows.len() + count, e))?;
            parts.push((symbols.base, symbols.publish(&mut ids), part));
        }
    }
    rows.reserve(count);
    parts.par_iter_mut().for_each(|(base, codes, part)| {
        if !codes.is_empty() {
            for row in part {
                row.remap(*base, codes);
            }
        }
    });
    for (_, _, mut part) in parts {
        rows.append(&mut part);
    }
    Ok(())
}

/// Materialize the join of Method_ReturnType and Method_ParamTypes, not just
/// each raw row: repeated method IDs can contribute multiple values to either.
pub(crate) fn method_descriptors(
    methods: &[(IStr, IStr, IStr, IStr, IStr, IStr, i32)],
) -> Vec<(IStr, IStr)> {
    use std::collections::{BTreeMap, BTreeSet};

    let mut projected = BTreeMap::<IStr, (BTreeSet<IStr>, BTreeSet<IStr>)>::new();
    for &(method, _, params, _, returntype, _, _) in methods {
        let (returns, parameters) = projected.entry(method).or_default();
        returns.insert(returntype);
        parameters.insert(params);
    }
    let mut descriptors = Vec::new();
    for (method, (returns, parameters)) in projected {
        for returntype in returns {
            // DECODE R: method_descriptors' authored format! below needs return-type text to compute a new descriptor.
            let returntype = res(returntype);
            for &params in &parameters {
                // DECODE R: method_descriptors reads parameter text in opaque format! before interning the computed descriptor.
                descriptors.push((method, sym(&format!("{}({})", returntype, res(params)))));
            }
        }
    }
    descriptors.sort_unstable();
    descriptors.dedup();
    descriptors
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interner::res;

    fn load_full<T: Row>(path: &Path) -> io::Result<Vec<T>> {
        let mut inputs = FullInputs::open(path.parent().unwrap())?;
        let rows = inputs.load(path.file_name().unwrap().to_str().unwrap())?;
        inputs.finish()?;
        Ok(rows)
    }

    #[test]
    fn full_input_publishes_first_sight_in_file_order_across_chunks() {
        let path = std::env::temp_dir().join(format!("doop-order-{}.facts", std::process::id()));
        let known = sym("order/known").code();
        let mut text = "order/Z\t-1\torder/known\n".repeat(CHUNK / 12);
        text.push_str(&"order/A\t0\torder/Z\n".repeat(CHUNK / 8));
        text.push_str("order/A\t0\torder/Z\norder/M\t9223372036854775807\t \r\norder/Z\t0\t");
        std::fs::write(&path, text).unwrap();
        for width in [4, 1, 2] {
            let rows = rayon::ThreadPoolBuilder::new()
                .num_threads(width)
                .build()
                .unwrap()
                .install(|| load_full::<(u32, i64, u32)>(&path))
                .unwrap();
            let z = sym("order/Z").code();
            let a = sym("order/A").code();
            let m = sym("order/M").code();
            assert!(known < z && z < a && a < m);
            assert_eq!(
                rows,
                [
                    (z, -1, known),
                    (z, 0, sym("").code()),
                    (a, 0, z),
                    (m, i64::MAX, sym(" \r").code()),
                ]
            );
        }
        std::fs::remove_file(&path).unwrap();
        assert_eq!(
            load_full::<(u32,)>(&path).unwrap_err().kind(),
            io::ErrorKind::NotFound
        );
    }

    #[test]
    fn parallel_diagnostics_report_first_bad_row_not_first_worker() {
        let path = std::env::temp_dir().join(format!("doop-error-{}.facts", std::process::id()));
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(3)
            .build()
            .unwrap();
        for (bad, expected) in [
            (&b"bad\t1\textra\n"[..], "expected 2 columns"),
            (b"bad\t9223372036854775808\n", "number too large"),
            (b"\xff\t1\n", "utf-8"),
        ] {
            let mut bytes = b"valid\t1\n".repeat(CHUNK / 4);
            bytes.extend_from_slice(bad);
            bytes.extend_from_slice(&b"valid\t1\n".repeat(CHUNK / 4));
            bytes.extend_from_slice(b"missing\n");
            std::fs::write(&path, bytes).unwrap();
            let error = pool.install(|| load_full::<(u32, i64)>(&path)).unwrap_err();
            assert_eq!(error.kind(), io::ErrorKind::InvalidData);
            let message = error.to_string();
            assert!(
                message.contains(&format!("{}:{}: ", path.display(), CHUNK / 4 + 1)),
                "{message}"
            );
            assert!(message.contains(expected), "{message}");
        }
        std::fs::remove_file(&path).unwrap();
    }

    #[test]
    fn parallel_micro_preserves_certified_order_and_handles_window_crossings() {
        use sha2::{Digest, Sha256};
        let path = std::env::temp_dir().join(format!("doop-window-{}.facts", std::process::id()));
        let mut bytes = b"2\twindow/Z\r\n".to_vec();
        bytes.resize(WINDOW + 4, b'0');
        bytes.extend_from_slice(b"1\twindow/A\r\n0\twindow/Z");
        std::fs::write(&path, &bytes).unwrap();
        let hash = Sha256::digest(&bytes).into();
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(2)
            .build()
            .unwrap();
        let read = |hash| {
            pool.install(|| {
                read_rows::<(i32, IStr)>(
                    &path,
                    File::open(&path).unwrap(),
                    Some(hash),
                    Input::Micro(&Manifest::default()),
                )
            })
            .unwrap()
        };
        let rows = read(hash);
        let z = sym("window/Z");
        let a = sym("window/A");
        assert_eq!(rows, [(2, z), (1, a), (0, z)]);
        assert_eq!(read([0; 32]), [(0, z), (1, a), (2, z)]);
        std::fs::remove_file(&path).unwrap();
    }

    #[test]
    fn read_ahead_reuses_buffers_without_losing_rows_or_error_offsets() {
        let path =
            std::env::temp_dir().join(format!("doop-read-ahead-{}.facts", std::process::id()));
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(3)
            .build()
            .unwrap();
        let line = format!("{}\t-8\n", "read-ahead".repeat(101));
        let n = 3 * WINDOW / line.len() + 1;
        let mut text = line.repeat(n);
        text.push_str("tail\t9");
        std::fs::write(&path, &text).unwrap();
        let load = || pool.install(|| load_full::<(u32, i64)>(&path));
        let rows = load().unwrap();
        assert_eq!(
            rows,
            [
                (sym(&"read-ahead".repeat(101)).code(), -8),
                (sym("tail").code(), 9)
            ]
        );
        text.push_str("\nmalformed");
        std::fs::write(&path, text).unwrap();
        let message = load().unwrap_err().to_string();
        assert_eq!(
            message,
            format!("{}:{}: expected 2 columns", path.display(), n + 2)
        );
        std::fs::remove_file(&path).unwrap();
    }

    #[test]
    fn file_loading_deduplicates_complete_rows_not_leading_keys() {
        let path =
            std::env::temp_dir().join(format!("doop-set-input-{}.facts", std::process::id()));
        std::fs::write(&path, "2\t7\n1\t9\n2\t7\n1\t8\n").unwrap();
        let rows = load::<(i32, i32)>(&path, Input::Micro(&Manifest::default()), None).unwrap();
        std::fs::remove_file(&path).unwrap();
        assert_eq!(rows, [(1, 8), (1, 9), (2, 7)]);
    }

    #[test]
    fn manifest_override_skips_only_hash_bound_verified_sets() {
        use sha2::{Digest, Sha256};
        let root = std::env::temp_dir().join(format!("doop-manifest-{}", std::process::id()));
        std::fs::create_dir_all(&root).unwrap();
        let path = root.join("FormalParam.facts");
        let manifest_path = root.join("override.json");
        let bytes = b"2\tx\ty\r\n1\tx\ty\r\n";
        std::fs::write(&path, bytes).unwrap();
        let certificate = serde_json::json!({
            "version": 1, "relations": {"FormalParam.facts": {
                "types": ["i32", "string", "string"],
                "verified_keys": [{"columns": [0, 1, 2], "set": "verified",
                    "sha256": format!("{:x}", Sha256::digest(bytes))}]
            }}
        });
        let save = |value: &serde_json::Value| {
            std::fs::write(&manifest_path, serde_json::to_vec(value).unwrap()).unwrap();
        };
        let load = |manifest: Option<&Path>| {
            crate::Facts::load_with_manifest(&root, manifest)
                .unwrap()
                .formalparam
                .into_iter()
                .map(|row| row.0)
                .collect::<Vec<_>>()
        };
        save(&certificate);
        assert_eq!(load(None), [1, 2]);
        assert_eq!(load(Some(&manifest_path)), [2, 1]);
        std::fs::copy(&manifest_path, root.join(crate::manifest::DEFAULT_MANIFEST)).unwrap();
        assert_eq!(load(None), [2, 1]);
        assert_eq!(load(Some(&root.join("missing.json"))), [1, 2]);
        for change in ["unverified", "wrong-decoder", "wrong-version"] {
            let mut invalid = certificate.clone();
            match change {
                "unverified" => {
                    invalid["relations"]["FormalParam.facts"]["verified_keys"][0]["set"] =
                        "assumed".into()
                }
                "wrong-decoder" => {
                    invalid["relations"]["FormalParam.facts"]["types"][0] = "string".into()
                }
                _ => invalid["version"] = 2.into(),
            }
            save(&invalid);
            assert_eq!(load(Some(&manifest_path)), [1, 2]);
        }
        save(&certificate);
        std::fs::write(&path, b"2\tx\ty\n1\tx\ty\n2\tx\ty\n").unwrap();
        assert_eq!(load(Some(&manifest_path)), [1, 2]);
        std::fs::write(&manifest_path, b"not json").unwrap();
        assert_eq!(load(Some(&manifest_path)), [1, 2]);
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn descriptors_join_projections_and_deduplicate() {
        let method = sym("method");
        let unused = sym("");
        let row = |params, returns| (method, unused, sym(params), unused, sym(returns), unused, 0);
        let methods = [row("int", "void"), row("int", "void"), row("long", "int")];
        let mut expected = ["void(int)", "void(long)", "int(int)", "int(long)"]
            .map(|descriptor| (method, sym(descriptor)))
            .to_vec();
        expected.sort_unstable();
        assert_eq!(method_descriptors(&methods), expected);
        assert!(method_descriptors(&[]).is_empty());
    }

    #[test]
    fn exact_columns_and_empty_strings() {
        let (index, name, empty) = <(i32, IStr, IStr)>::parse("-3\tname\t").unwrap();
        assert_eq!(index, -3);
        // DECODE P: exact_columns_and_empty_strings exposes the parsed name for a diagnostic answer assertion.
        assert_eq!(&*res(name), "name");
        // DECODE P: exact_columns_and_empty_strings exposes the empty symbol for a diagnostic answer assertion.
        assert_eq!(&*res(empty), "");
        assert!(<(IStr, IStr)>::parse("one").is_err());
        assert!(<(IStr,)>::parse("one\ttwo").is_err());
        assert!(<(i32,)>::parse("2147483648").is_err());
    }
}
