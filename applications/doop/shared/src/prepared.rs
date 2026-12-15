//! Explicit, standalone DOOP inputs, not a cache of a mutable facts directory.
//! `doop-prepare SOURCE NEW_DEST` uses the micro schema (optional files, i32,
//! strip one trailing CR). `doop-prepare --full SCHEMA.json SOURCE NEW_DEST`
//! requires every file in a JSON object such as
//! `{"FormalParam.facts":["i64","string","string"]}` and preserves CR.
//! Emit the keys in the program's load order. Each relation stores only its
//! additions to the artifact-wide dictionary, in first-sight order **before**
//! sorting rows. The reader verifies the ordered file digests, publishing each
//! batch in turn so program literals and derived symbols can precede or interleave
//! the files. No process IDs or Rust tuple layouts persist.

use crate::{Facts, IStr, interner::publish_strings, loader::Row};
use ahash::RandomState;
use rayon::prelude::*;
use serde::{Deserializer, de};
use std::{
    collections::HashMap,
    fmt,
    fs::{self, File},
    io::{self, Write},
    path::Path,
};

const MARKER: &str = "doop-prepared";
// Invalid UTF-8 so that an input stripped of its marker cannot pass as TSV.
const MAGIC: &[u8; 8] = b"\xffDOOP\x02\0\0";
const PARALLEL_ROWS: usize = 32 * 1024;

type Ranks = HashMap<Box<str>, u32, RandomState>;
type Schema = Vec<(String, Vec<String>)>;

fn invalid(message: impl Into<String>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message.into())
}

fn at(path: &Path, error: io::Error) -> io::Error {
    io::Error::new(error.kind(), format!("{}: {error}", path.display()))
}

// A serde_json::Map can alphabetize the keys and discard duplicate entries.
fn full_schema(path: &Path) -> io::Result<Schema> {
    struct Relations;
    impl<'de> de::Visitor<'de> for Relations {
        type Value = Schema;

        fn expecting(&self, fmt: &mut fmt::Formatter<'_>) -> fmt::Result {
            fmt.write_str("a map of .facts filenames to arrays of column types")
        }

        fn visit_map<A: de::MapAccess<'de>>(self, mut map: A) -> Result<Schema, A::Error> {
            let mut entries = Schema::new();
            while let Some((name, columns)) = map.next_entry::<String, Vec<String>>()? {
                if entries.iter().any(|(other, _)| other == &name) {
                    return Err(de::Error::custom(format!("duplicate relation {name}")));
                }
                entries.push((name, columns));
            }
            Ok(entries)
        }
    }
    let bytes = fs::read(path)?;
    let mut json = serde_json::Deserializer::from_slice(&bytes);
    let schema = (&mut json).deserialize_map(Relations)?;
    json.end()?;
    if schema.is_empty() {
        return Err(invalid("empty full DOOP input schema"));
    }
    Ok(schema)
}

#[derive(Clone, Copy)]
enum Column {
    Symbol = 1,
    I32 = 2,
    I64 = 3,
}

struct Layout {
    header: Vec<u8>,
    columns: Vec<Column>,
    width: usize,
}

impl Layout {
    fn new(name: &str, full: bool, types: &[impl AsRef<str>]) -> io::Result<Self> {
        if !name.ends_with(".facts")
            || Path::new(name).file_name() != Some(std::ffi::OsStr::new(name))
        {
            return Err(invalid(format!("expected a .facts filename: {name:?}")));
        }
        if !(1..=9).contains(&types.len()) {
            return Err(invalid("expected one to nine columns"));
        }
        let mut header = Vec::with_capacity(MAGIC.len() + 3 + name.len() + types.len());
        header.extend_from_slice(MAGIC);
        header.extend_from_slice(&[full as u8, types.len() as u8]);
        let mut width = 0;
        let mut columns = Vec::with_capacity(types.len());
        for ty in types {
            let column = match ty.as_ref() {
                "string" => Column::Symbol,
                "i32" if !full => Column::I32,
                "i64" if full => Column::I64,
                other => return Err(invalid(format!("unexpected column type {other:?}"))),
            };
            width += if matches!(column, Column::I64) { 8 } else { 4 };
            header.push(column as u8);
            columns.push(column);
        }
        header.extend_from_slice(name.as_bytes());
        header.push(0);
        Ok(Self {
            header,
            columns,
            width,
        })
    }
}

fn digest(bytes: &[u8], parallel: bool) -> blake3::Hash {
    if parallel && bytes.len() >= 256 * 1024 {
        blake3::Hasher::new().update_rayon(bytes).finalize()
    } else {
        blake3::hash(bytes)
    }
}

/// One ordered pass over an immutable prepared directory. Finish the pass with
/// [`Reader::finish`] to reject a program that omits a suffix of the input plan.
pub struct Reader {
    remaining: Vec<[u8; blake3::OUT_LEN]>,
    symbols: Vec<IStr>,
}

/// Open the ordered file-digest manifest. Only absence denotes raw input;
/// incomplete or unsupported preparations are errors.
pub fn open(directory: &Path) -> io::Result<Option<Reader>> {
    let path = directory.join(MARKER);
    let marker = match fs::read(&path) {
        Ok(marker) => marker,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(at(&path, e)),
    };
    let malformed = || at(&path, invalid("incomplete or unknown prepared input"));
    let end = marker
        .len()
        .checked_sub(blake3::OUT_LEN)
        .ok_or_else(malformed)?;
    let (plan, expected) = marker.split_at(end);
    let hashes = plan.strip_prefix(MAGIC).ok_or_else(malformed)?;
    if hashes.is_empty()
        || hashes.len() % blake3::OUT_LEN != 0
        || blake3::hash(plan).as_bytes() != expected
    {
        return Err(malformed());
    }
    Ok(Some(Reader {
        remaining: hashes
            .rchunks_exact(blake3::OUT_LEN)
            .map(|hash| hash.try_into().unwrap())
            .collect(),
        symbols: Vec::new(),
    }))
}

/// Prepare once into a new directory outside the raw tree. An omitted micro
/// relation is recorded as an explicit empty file; every file is mandatory on
/// reload. `full_schema_path` selects full DOOP; see the module for its format.
pub fn prepare(source: &Path, dest: &Path, full_schema_path: Option<&Path>) -> io::Result<()> {
    let source = source.canonicalize().map_err(|e| at(source, e))?;
    if !source.is_dir() || open(&source)?.is_some() {
        return Err(at(&source, invalid("expected a raw facts directory")));
    }
    let parent = dest
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    if parent.canonicalize()?.starts_with(&source) {
        return Err(invalid("destination must be outside the source directory"));
    }
    let full = full_schema_path.is_some();
    let schema = match full_schema_path {
        Some(path) => full_schema(path).map_err(|e| at(path, e))?,
        None => Facts::input_schema()
            .into_iter()
            .map(|(name, types)| (name.into(), types.iter().map(|&ty| ty.into()).collect()))
            .collect(),
    };
    // create_dir claims a new destination atomically, without replacing even
    // an empty directory. Only publish the version after all writes succeed.
    fs::create_dir(dest).map_err(|e| at(dest, e))?;
    let result = (|| {
        let mut marker = File::create_new(dest.join(MARKER))?;
        let mut plan = MAGIC.to_vec();
        let mut ranks = Ranks::default();
        for (name, types) in schema {
            let layout =
                Layout::new(&name, full, &types).map_err(|e| invalid(format!("{name}: {e}")))?;
            let path = source.join(&name);
            let text = match fs::read_to_string(&path) {
                Ok(text) => text,
                Err(e) if !full && e.kind() == io::ErrorKind::NotFound => String::new(),
                Err(e) => return Err(at(&path, e)),
            };
            let bytes = encode(&layout, full, &text, &mut ranks).map_err(|e| at(&path, e))?;
            plan.extend_from_slice(digest(&bytes, true).as_bytes());
            let output = dest.join(name);
            File::create_new(&output)
                .and_then(|mut f| f.write_all(&bytes))
                .map_err(|e| at(&output, e))?;
        }
        let hash = blake3::hash(&plan);
        plan.extend_from_slice(hash.as_bytes());
        marker.write_all(&plan)
    })();
    if result.is_err() {
        let _ = fs::remove_dir_all(dest);
    }
    result
}

fn encode(layout: &Layout, full: bool, text: &str, ranks: &mut Ranks) -> io::Result<Vec<u8>> {
    let arity = layout.columns.len();
    let base = u32::try_from(ranks.len()).map_err(|_| invalid("too many symbols"))?;
    let mut strings = Vec::new();
    let mut keys = Vec::new();
    for (line_num, line) in text.split_terminator('\n').enumerate() {
        let line = if full {
            line
        } else {
            line.strip_suffix('\r').unwrap_or(line)
        };
        let mut fields = line.split('\t');
        let arity_error = || invalid(format!("{}: expected {arity} columns", line_num + 1));
        let number_error = |e| invalid(format!("{}: {e}", line_num + 1));
        for col in &layout.columns {
            let field = fields.next().ok_or_else(arity_error)?;
            keys.push(match col {
                Column::I32 => i64::from(field.parse::<i32>().map_err(number_error)?),
                Column::I64 => field.parse::<i64>().map_err(number_error)?,
                Column::Symbol => match ranks.get(field) {
                    Some(&id) => i64::from(id),
                    None => {
                        let id =
                            u32::try_from(ranks.len()).map_err(|_| invalid("too many symbols"))?;
                        ranks.insert(field.into(), id);
                        strings.push(field);
                        i64::from(id)
                    }
                },
            });
        }
        if fields.next().is_some() {
            return Err(arity_error());
        }
    }
    let row = |i: usize| &keys[i..i + arity];
    let mut order: Vec<_> = (0..keys.len()).step_by(arity).collect();
    order.par_sort_unstable_by_key(|&i| row(i));
    order.dedup_by_key(|i| row(*i));

    // LE wire format after schema header: previous and new dictionary counts,
    // row count, string lengths, concatenated UTF-8, packed fields.
    let size = layout.header.len()
        + 16
        + strings.len() * 4
        + strings.iter().map(|s| s.len()).sum::<usize>()
        + layout.width * order.len();
    let mut bytes = Vec::with_capacity(size);
    bytes.extend_from_slice(&layout.header);
    bytes.extend_from_slice(&base.to_le_bytes());
    let count = u32::try_from(strings.len()).map_err(|_| invalid("too many symbols"))?;
    bytes.extend_from_slice(&count.to_le_bytes());
    bytes.extend_from_slice(&(order.len() as u64).to_le_bytes());
    for text in &strings {
        let len = u32::try_from(text.len()).map_err(|_| invalid("symbol too long"))?;
        bytes.extend_from_slice(&len.to_le_bytes());
    }
    for text in strings {
        bytes.extend_from_slice(text.as_bytes());
    }
    for i in order {
        for (&key, col) in row(i).iter().zip(&layout.columns) {
            match col {
                Column::Symbol | Column::I32 => {
                    bytes.extend_from_slice(&(key as u32).to_le_bytes())
                }
                Column::I64 => bytes.extend_from_slice(&key.to_le_bytes()),
            }
        }
    }
    Ok(bytes)
}

#[inline]
fn take<const N: usize>(bytes: &mut &[u8]) -> io::Result<[u8; N]> {
    let (head, tail) = bytes
        .split_at_checked(N)
        .ok_or_else(|| invalid("truncated input"))?;
    *bytes = tail;
    Ok(head.try_into().unwrap())
}

/// Typed row cursor used by the shared tuple decoder after schema validation.
pub struct Fields<'a> {
    bytes: &'a [u8],
    symbols: &'a [IStr],
}

impl Fields<'_> {
    #[inline]
    pub fn symbol(&mut self) -> io::Result<IStr> {
        let code = u32::from_le_bytes(take(&mut self.bytes)?);
        self.symbols
            .get(code as usize)
            .copied()
            .ok_or_else(|| invalid("unknown local symbol"))
    }

    #[inline]
    pub fn i32(&mut self) -> io::Result<i32> {
        Ok(i32::from_le_bytes(take(&mut self.bytes)?))
    }

    #[inline]
    pub fn i64(&mut self) -> io::Result<i64> {
        Ok(i64::from_le_bytes(take(&mut self.bytes)?))
    }
}

fn read_relation(path: &Path, parallel: bool) -> io::Result<Vec<u8>> {
    #[cfg(target_os = "linux")]
    if parallel {
        use std::os::unix::fs::FileExt;
        const CHUNK: usize = 512 * 1024;
        let file = File::open(path)?;
        let len = file.metadata()?.len();
        if len >= 4 << 20 {
            let len = usize::try_from(len).map_err(|_| invalid("relation too large"))?;
            let mut bytes = vec![0; len];
            bytes
                .par_chunks_mut(CHUNK)
                .enumerate()
                .try_for_each(|(i, chunk)| file.read_exact_at(chunk, (i * CHUNK) as u64))?;
            return Ok(bytes);
        }
        let mut bytes = Vec::with_capacity(len as usize);
        std::io::Read::read_to_end(&mut &file, &mut bytes)?;
        return Ok(bytes);
    }
    fs::read(path)
}

impl Reader {
    /// Load the next mandatory relation using its original `.facts` name.
    /// `full` selects the CR/numeric mode. Sequential controls disable `parallel`.
    pub fn load<T: Row>(&mut self, path: &Path, full: bool, parallel: bool) -> io::Result<Vec<T>> {
        let name = path
            .file_name()
            .and_then(|s| s.to_str())
            .ok_or_else(|| invalid("invalid filename"))?;
        let layout = Layout::new(name, full, T::TYPES)?;
        let expected = self
            .remaining
            .last()
            .ok_or_else(|| at(path, invalid("extra relation")))?;
        let bytes = read_relation(path, parallel).map_err(|e| at(path, e))?;
        if digest(&bytes, parallel).as_bytes() != expected {
            return Err(at(
                path,
                invalid("prepared checksum mismatch or wrong input order"),
            ));
        }
        let rows = decode(&layout, &bytes, &mut self.symbols, parallel).map_err(|e| at(path, e))?;
        self.remaining.pop();
        Ok(rows)
    }

    /// Check that the program did not silently omit any trailing relations.
    pub fn finish(self) -> io::Result<()> {
        if self.remaining.is_empty() {
            Ok(())
        } else {
            Err(invalid(format!(
                "{} unread prepared relations",
                self.remaining.len()
            )))
        }
    }
}

fn decode<T: Row>(
    layout: &Layout,
    bytes: &[u8],
    symbols: &mut Vec<IStr>,
    parallel: bool,
) -> io::Result<Vec<T>> {
    let length_error = || invalid("invalid prepared input length");
    let mut data = bytes
        .strip_prefix(layout.header.as_slice())
        .ok_or_else(|| invalid("wrong prepared version, relation, mode or schema"))?;
    let base = u32::from_le_bytes(take(&mut data)?) as usize;
    if base != symbols.len() {
        return Err(invalid("wrong prepared dictionary base"));
    }
    let count = u32::from_le_bytes(take(&mut data)?) as usize;
    let rows = usize::try_from(u64::from_le_bytes(take(&mut data)?)).map_err(|_| length_error())?;
    let row_bytes = rows.checked_mul(layout.width).ok_or_else(length_error)?;
    let sizes = count.checked_mul(4).ok_or_else(length_error)?;
    let (mut lengths, body) = data.split_at_checked(sizes).ok_or_else(length_error)?;
    let (text, packed) = body.split_at(body.len().checked_sub(row_bytes).ok_or_else(length_error)?);
    let symbol_columns = layout
        .columns
        .iter()
        .filter(|col| matches!(col, Column::Symbol))
        .count();
    if count > rows * symbol_columns {
        return Err(length_error());
    }
    let mut text = std::str::from_utf8(text).map_err(|e| invalid(e.to_string()))?;
    let mut strings = Vec::with_capacity(count);
    for _ in 0..count {
        let len = u32::from_le_bytes(take(&mut lengths)?) as usize;
        let (value, rest) = text.split_at_checked(len).ok_or_else(length_error)?;
        strings.push(value);
        text = rest;
    }
    if !text.is_empty() {
        return Err(length_error());
    }
    if !strings.is_empty() {
        let additions = publish_strings(&strings, parallel);
        if symbols.is_empty() {
            *symbols = additions;
        } else {
            symbols.extend(additions);
        }
    }
    drop(strings);
    let symbols = symbols.as_slice();
    let mut result = Vec::<T>::with_capacity(rows);
    let parallel = parallel && rows >= PARALLEL_ROWS;
    let width = layout.width;
    let decode_row = |bytes: &[u8]| T::from_prepared(&mut Fields { bytes, symbols });
    if parallel {
        // Write disjoint blocks directly into the final vector. Collecting a
        // fallible parallel iterator would copy each worker's output again.
        const BLOCK: usize = 4096;
        result.spare_capacity_mut()[..rows]
            .par_chunks_mut(BLOCK)
            .zip(packed.par_chunks(BLOCK * width))
            .try_for_each(|(slots, block)| -> io::Result<()> {
                for (slot, bytes) in slots.iter_mut().zip(block.chunks_exact(width)) {
                    slot.write(decode_row(bytes)?);
                }
                Ok(())
            })?;
        // SAFETY: packed.len() == rows * width, so both zips cover every
        // slot exactly once. Errors return above with length zero (T: Copy).
        unsafe { result.set_len(rows) };
    } else {
        for bytes in packed.chunks_exact(width) {
            result.push(decode_row(bytes)?);
        }
    }
    // Literals or derived symbols may invalidate the offline prediction.
    // The set boundary always uses actual process-global codes.
    if !result.windows(2).all(|pair| pair[0] < pair[1]) {
        if parallel {
            result.par_sort_unstable();
        } else {
            result.sort_unstable();
        }
        result.dedup();
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interner::sym;
    use std::{fmt::Write as _, path::PathBuf};

    struct Fixture {
        source: PathBuf,
        dest: PathBuf,
        schema: PathBuf,
    }

    impl Fixture {
        fn new(name: &str) -> Self {
            let root = std::env::temp_dir().join(format!("doop-{name}-{}", std::process::id()));
            fs::create_dir(&root).unwrap();
            let source = root.join("raw");
            fs::create_dir(&source).unwrap();
            Self {
                source,
                dest: root.join("prepared"),
                schema: root.join("schema.json"),
            }
        }
    }

    impl Drop for Fixture {
        fn drop(&mut self) {
            fs::remove_dir_all(self.source.parent().unwrap()).unwrap();
        }
    }

    #[test]
    fn first_sight_respects_literals_interleaving_and_file_order() {
        let f = Fixture::new("prepared-order");
        fs::write(
            &f.schema,
            r#"{"A.facts":["string","i64","string"],"B.facts":["string"]}"#,
        )
        .unwrap();
        fs::write(
            f.source.join("A.facts"),
            concat!(
                "pd/z\t-1\tpd/shared\npd/a\t9223372036854775807\tpd/z\n",
                "pd/shared\t-9223372036854775808\tpd/cr\r\npd/z\t-1\tpd/shared\npd/z\t0\t"
            ),
        )
        .unwrap();
        fs::write(
            f.source.join("B.facts"),
            "pd/shared\npd/literal\npd/shared\npd/fence\n",
        )
        .unwrap();
        prepare(&f.source, &f.dest, Some(&f.schema)).unwrap();
        let mut wrong = open(&f.dest).unwrap().unwrap();
        assert!(
            wrong
                .load::<(u32,)>(&f.dest.join("B.facts"), true, true)
                .is_err()
        );
        assert!(wrong.finish().is_err());
        let mut input = crate::FullInputs::open(&f.dest).unwrap();
        let shared = sym("pd/shared").code(); // program literal
        let a = input.load::<(u32, i64, u32)>("A.facts").unwrap();
        let z = sym("pd/z").code();
        let second = sym("pd/a").code();
        let fence = sym("pd/fence").code(); // derived between files
        let b = input.load::<(u32,)>("B.facts").unwrap();
        input.finish().unwrap();
        let literal = sym("pd/literal").code();
        assert_eq!(b, [(shared,), (fence,), (literal,)]);
        assert!(shared < z && z < second && second < fence && fence < literal);
        assert_eq!(
            a,
            [
                (shared, i64::MIN, sym("pd/cr\r").code()),
                (z, -1, shared),
                (z, 0, sym("").code()),
                (second, i64::MAX, z),
            ]
        );
        let mut wrong = open(&f.dest).unwrap().unwrap();
        let path = f.dest.join("A.facts");
        assert!(
            wrong
                .load::<(IStr, i32, IStr)>(&path, false, false)
                .is_err()
        );
        assert!(wrong.load::<(u32,)>(&path, true, false).is_err());
        let mut corrupt = fs::read(&path).unwrap();
        corrupt[0] ^= 1;
        fs::write(&path, corrupt).unwrap();
        let err = wrong
            .load::<(u32, i64, u32)>(&path, true, false)
            .unwrap_err();
        assert!(err.to_string().contains("checksum"));
    }

    #[test]
    fn micro_is_a_standalone_snapshot_with_explicit_empty_relations() {
        let f = Fixture::new("prepared-micro");
        let raw = f.source.join("FormalParam.facts");
        fs::write(&raw, "2147483648\tv\tm\n").unwrap();
        assert!(prepare(&f.source, &f.dest, None).is_err());
        fs::write(&raw, "-2147483648\tv\tm\r\n-2147483648\tv\tm\r").unwrap();
        assert!(prepare(&f.source, &f.source.join("nested"), None).is_err());
        fs::write(
            f.source.join("Method.facts"),
            "pd/m\tname\tparams\tclass\tpd/ret\tdesc\t0\n",
        )
        .unwrap();
        fs::write(
            f.source.join("DirectSuperclass.facts"),
            "pd/ret(params)\tpd/parent\n",
        )
        .unwrap();
        prepare(&f.source, &f.dest, None).unwrap();
        assert!(open(&f.source).unwrap().is_none());
        fs::write(&raw, "42\tother\tnew\n").unwrap();
        assert_eq!(
            prepare(&f.source, &f.dest, None).unwrap_err().kind(),
            io::ErrorKind::AlreadyExists
        );
        let expected = [(i32::MIN, sym("v"), sym("m"))];
        let facts = Facts::load(&f.dest).unwrap();
        assert_eq!(facts.formalparam, expected);
        let descriptor = facts.method_descriptor[0].1;
        let (child, parent) = facts.directsuperclass[0];
        assert_eq!(child, descriptor);
        assert!(descriptor < parent);
        assert_eq!(Facts::load_for_gpu(&f.dest).unwrap().formalparam, expected);
        fs::remove_file(f.dest.join("Method.facts")).unwrap();
        assert!(Facts::load(&f.dest).is_err());
        fs::write(f.dest.join(MARKER), b"").unwrap();
        assert!(open(&f.dest).is_err());
    }

    #[test]
    fn full_requires_valid_files_and_schema() {
        let f = Fixture::new("prepared-invalid");
        for schema in [
            r#"{"../Escape.facts":["string"]}"#,
            r#"{"A.facts":["i32"]}"#,
            r#"{"A.facts":["i64"],"A.facts":["string"]}"#,
        ] {
            fs::write(&f.schema, schema).unwrap();
            assert_eq!(
                prepare(&f.source, &f.dest, Some(&f.schema))
                    .unwrap_err()
                    .kind(),
                io::ErrorKind::InvalidData
            );
        }
        fs::write(&f.schema, r#"{"A.facts":["i64"]}"#).unwrap();
        assert_eq!(
            prepare(&f.source, &f.dest, Some(&f.schema))
                .unwrap_err()
                .kind(),
            io::ErrorKind::NotFound
        );
        for bad in ["12\r\n", "12\t13\n", "9223372036854775808\n"] {
            fs::write(f.source.join("A.facts"), bad).unwrap();
            assert!(prepare(&f.source, &f.dest, Some(&f.schema)).is_err());
        }
    }

    #[test]
    fn bound_dictionary_base_lengths_and_codes_before_indexing() {
        let layout = Layout::new("One.facts", true, &["string"]).unwrap();
        let bytes = encode(&layout, true, "pd/one\n", &mut Ranks::default()).unwrap();
        let start = layout.header.len();
        for range in [
            start..start + 4,
            start + 4..start + 8,
            start + 8..start + 16,
            start + 16..start + 20,
            bytes.len() - 4..bytes.len(),
        ] {
            let mut bad = bytes.clone();
            bad[range].fill(0xff);
            let err = decode::<(u32,)>(&layout, &bad, &mut Vec::new(), false).unwrap_err();
            assert_eq!(err.kind(), io::ErrorKind::InvalidData);
        }
    }

    #[test]
    fn parallel_decode_keeps_last_partial_block_and_signed_order() {
        let layout = Layout::new("Numbers.facts", true, &["i64"]).unwrap();
        let mut raw = String::new();
        let n = PARALLEL_ROWS as i64 + 17;
        for i in (0..n).rev() {
            writeln!(raw, "{}", i - n).unwrap();
        }
        let bytes = encode(&layout, true, &raw, &mut Ranks::default()).unwrap();
        let rows = decode::<(i64,)>(&layout, &bytes, &mut Vec::new(), true).unwrap();
        assert!(rows.into_iter().map(|(i,)| i).eq(-n..0));
    }
}
