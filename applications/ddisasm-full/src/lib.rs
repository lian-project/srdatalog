//! The full pinned Souffle ddisasm extraction (`ddisasm.dl`, 156 ordinary
//! clauses, 99 inputs, 37 outputs) as one mini_linq `datalog!` program.
//!
//! `src/generated.rs` holds the program and `src/generated.schema.json` its
//! relation, rule and output record. Both began as a mechanical translation of
//! the pinned source and are now maintained by hand: edit rules, atom order
//! and the record together. Logical values: symbols are interned `u32`
//! identities, `unsigned`/`address` are `u64`, `number` is `i64`, and the
//! `stack_var` record is two columns. Stored columns hold PatchedWindow32 word codes
//! (`cq_word`, `u32`/`i32`): [`encode_inputs`] ranks every out-of-window input
//! word into the static dictionary, rules decode/lookup/intern explicitly, and
//! [`Results::write`] decodes. Byte-reading functors are joins on the
//! host memory image `mem(ea,width,unsigned,signed)`; `range` (DL:697) is an
//! equality-only recursive walk (`range689_src`, `range689_elem`). `value_reg` subsumption is dropped, so
//! that relation keeps every Steps value (user decision; compare keys and
//! per-key minimum Steps against Souffle).
//!
//! Writing a rule. Every clause keeps its label `L<source line>_<head>`.
//! Positive atoms that read no computed binding come first, as one contiguous
//! prefix: `driver(delta_first)` reorders only that prefix. Computed bindings
//! and the atoms keyed by them follow in dependency order, then guards and
//! negations. A computed value that keys a positive atom is encoded with
//! `words.lookup_*` (an absent word matches nothing); a stored computed value
//! with `words.intern_*`, unless the body already matched the same expression.
//! Arithmetic decodes its operands (`words.dec_*`) and wraps in Souffle's
//! 64-bit domain. Ordered `where` predicates compare codes only when neither
//! column can hold a dynamic code; otherwise write `if` over decoded words.
//! Literals must lie in the code window. A byte-reading functor is one join
//! per distinct `(ea, width)` on `r_mem`.
#![recursion_limit = "4096"]
#![allow(non_snake_case)]

mod generated;
mod liveness;
mod segments;
pub use generated::*;

pub use cq_word;
use std::collections::HashMap;
use std::io::Write;
use std::path::Path;

pub type Result<T, E = Box<dyn std::error::Error + Send + Sync>> = std::result::Result<T, E>;

/// One symbol table for every input column and source literal.
#[derive(Default)]
pub struct Interner {
    ids: HashMap<Box<str>, u32>,
    names: Vec<Box<str>>,
}

impl Interner {
    pub fn intern(&mut self, name: &str) -> u32 {
        if let Some(&id) = self.ids.get(name) {
            return id;
        }
        let id = u32::try_from(self.names.len()).expect("more than 2^32 symbols");
        self.names.push(name.into());
        self.ids.insert(name.into(), id);
        id
    }
    pub fn name(&self, id: u32) -> &str {
        &self.names[id as usize]
    }
    pub fn len(&self) -> usize {
        self.names.len()
    }
    pub fn is_empty(&self) -> bool {
        self.names.is_empty()
    }
}

/// Names of one chunk that the table does not hold yet, in first-sight order.
#[derive(Default)]
struct Proposed<'a> {
    seen: std::collections::HashSet<&'a str>,
    order: Vec<&'a str>,
    interns: bool,
}

/// A file is read in two parallel passes: the first proposes its unseen names,
/// which are published in file order, and the second finds every name.
enum Symbols<'a, 'i> {
    Propose(&'i Interner, &'i mut Proposed<'a>),
    Find(&'i Interner),
}

/// One TSV row of a Souffle `.facts` file.
pub struct Row<'a, 'i> {
    fields: &'i [&'a str],
    symbols: Symbols<'a, 'i>,
}

impl<'a> Row<'a, '_> {
    fn field(&self, i: usize) -> Result<&'a str> {
        self.fields.get(i).copied().ok_or_else(|| format!("missing column {i}").into())
    }
    fn intern(&mut self, text: &'a str) -> Result<u32> {
        match &mut self.symbols {
            Symbols::Find(interner) => interner.ids.get(text).copied().ok_or_else(|| format!("unpublished symbol {text:?}").into()),
            Symbols::Propose(interner, proposed) => {
                proposed.interns = true;
                if !interner.ids.contains_key(text) && proposed.seen.insert(text) {
                    proposed.order.push(text);
                }
                Ok(0)
            }
        }
    }
    pub fn symbol(&mut self, i: usize) -> Result<u32> {
        let text = self.field(i)?;
        self.intern(text)
    }
    pub fn unsigned(&self, i: usize) -> Result<u64> {
        let text = self.field(i)?;
        text.parse().map_err(|e| format!("column {i} {text:?}: {e}").into())
    }
    pub fn number(&self, i: usize) -> Result<i64> {
        let text = self.field(i)?;
        text.parse().map_err(|e| format!("column {i} {text:?}: {e}").into())
    }
    /// `stack_var` record as Souffle serializes it: `[REG, -8]`.
    pub fn record(&mut self, i: usize) -> Result<(u32, i64)> {
        let text = self.field(i)?;
        let (reg, pos) = parse_record(text).ok_or_else(|| format!("column {i}: bad record {text:?}"))?;
        Ok((self.intern(reg)?, pos))
    }
}

fn split<'a>(line: &'a str, arity: usize, fields: &mut Vec<&'a str>) -> Result<()> {
    fields.clear();
    fields.extend(line.split('\t'));
    if fields.len() != arity {
        return Err(format!("{} columns, expected {arity}", fields.len()).into());
    }
    Ok(())
}

fn parse_record(text: &str) -> Option<(&str, i64)> {
    let inner = text.strip_prefix('[')?.strip_suffix(']')?;
    let (reg, pos) = inner.split_once(", ")?;
    Some((reg, pos.parse().ok()?))
}

/// The names of each chunk of `bytes` that `interner` does not hold, in file order.
fn proposals<'a, T>(
    bytes: &'a [u8],
    arity: usize,
    parse: &(impl Fn(&mut Row<'_, '_>) -> Result<T> + Sync),
    interner: &Interner,
) -> std::result::Result<Vec<Proposed<'a>>, fact_ingest::LineError> {
    let parts = fact_ingest::lines(bytes, Default::default, |(proposed, fields): &mut (Proposed<'a>, Vec<&'a str>), line| {
        split(line, arity, fields)?;
        parse(&mut Row { fields: &fields[..], symbols: Symbols::Propose(interner, proposed) })?;
        Ok(None::<()>)
    })?;
    Ok(parts.into_iter().map(|((proposed, _), _)| proposed).collect())
}

/// Read a Souffle TSV fact file into a deduplicated, sorted relation
/// (CQ inputs are sets of distinct complete rows).
pub fn read_facts<T: Ord + Send>(
    path: &Path,
    arity: usize,
    parse: impl Fn(&mut Row<'_, '_>) -> Result<T> + Sync,
    interner: &mut Interner,
) -> Result<Vec<T>> {
    let bytes = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let located = |e: fact_ingest::LineError| format!("{}:{e}", path.display());
    // A row format reads the same columns on every line: one line tells
    // whether the file names symbols at all.
    let first = &bytes[..bytes.iter().position(|&byte| byte == b'\n').unwrap_or(bytes.len())];
    let numeric = proposals(first, arity, &parse, interner).is_ok_and(|parts| parts.iter().all(|proposed| !proposed.interns));
    if !numeric {
        for proposed in proposals(&bytes, arity, &parse, interner).map_err(located)? {
            for name in proposed.order {
                interner.intern(name);
            }
        }
    }
    let interner = &*interner;
    let parts = fact_ingest::lines(&bytes, Vec::new, |fields, line| {
        split(line, arity, fields)?;
        Ok(Some(parse(&mut Row { fields: &fields[..], symbols: Symbols::Find(interner) })?))
    })
    .map_err(located)?;
    Ok(fact_ingest::set(parts.into_iter().map(|(_, rows)| rows)))
}

/// Host memory image `ea\twidth\tunsigned\tsigned`, one row per valid read.
pub fn read_memory(path: &Path) -> Result<Vec<(u64, u64, u64, i64)>> {
    let mut interner = Interner::default();
    read_facts(
        path,
        4,
        |row| Ok((row.unsigned(0)?, row.unsigned(1)?, row.unsigned(2)?, row.number(3)?)),
        &mut interner,
    )
}

pub fn write_rows<T>(
    path: &Path,
    rows: &[T],
    mut line: impl FnMut(&mut std::io::BufWriter<std::fs::File>, &T) -> std::io::Result<()>,
) -> Result<()> {
    let mut out = std::io::BufWriter::with_capacity(1 << 20, std::fs::File::create(path)?);
    for row in rows {
        line(&mut out, row)?;
    }
    out.flush()?;
    Ok(())
}

/// Load every input of `facts_dir`, the source facts and the memory image.
pub fn load(facts_dir: &Path, memory: &Path, interner: &mut Interner) -> Result<Facts> {
    let mut facts = Facts::default();
    load_inputs(facts_dir, interner, &mut facts)?;
    source_facts(&mut facts);
    facts.r_mem = read_memory(memory)?;
    Ok(facts)
}

/// Build the static word dictionary of `facts` and encode them.
pub fn encode_inputs(facts: Facts) -> Result<(Coded, cq_word::Dictionary)> {
    let distinct = input_words(&facts);
    let words = cq_word::Dictionary::new(|set| distinct.iter().for_each(|&word| set.add(word)))?;
    Ok((encode(facts, &words), words))
}

/// Static input code of `word` (every input word is in the dictionary).
pub fn code_u(words: &cq_word::Dictionary, word: u64) -> u32 {
    words.code(word).expect("input word missing from the static dictionary")
}

/// Signed view of [`code_u`].
pub fn code_n(words: &cq_word::Dictionary, word: i64) -> i32 {
    code_u(words, word as u64) as i32
}

// `driver(delta_first)`: each semi-naive version leads with its delta inside
// the contiguous positive prefix (rules keep positive atoms first).
// `phase-timing` prints per-round candidates/fresh rows to stderr.
pub mod engine {
    #[cfg(all(feature = "par", not(feature = "phase-timing")))]
    crate::ddisasm_full_engine!(run_par, &::cq_word::Dictionary, pipeline {
        seminaive = ::cq_datalog::passes::seminaive(driver(delta_first););
        storage_rewrites = [::cq_datalog_parallel::shard_storage(layouts(sharded))];
        round = [::cq_datalog_parallel::partition(threshold = 64)];
        print = ::cq_datalog_parallel::print_rounds;
    });
    #[cfg(all(feature = "par", feature = "phase-timing"))]
    crate::ddisasm_full_engine!(run_par, &::cq_word::Dictionary, pipeline {
        seminaive = ::cq_datalog::passes::seminaive(driver(delta_first););
        storage_rewrites = [::cq_datalog_parallel::shard_storage(layouts(sharded))];
        fork = ::cq_datalog::passes::fork(timing = phases;);
        round = [::cq_datalog_parallel::partition(threshold = 64)];
        print = ::cq_datalog_parallel::print_rounds;
    });
    #[cfg(feature = "seq")]
    crate::ddisasm_full_engine!(run_seq, &::cq_word::Dictionary, pipeline {
        seminaive = ::cq_datalog::passes::seminaive(driver(delta_first););
    });
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn records_and_rows_parse_like_souffle_output() {
        assert_eq!(parse_record("[RSP, -8]"), Some(("RSP", -8)));
        assert_eq!(parse_record("[RBP, 576]"), Some(("RBP", 576)));
        assert_eq!(parse_record("RSP, 8"), None);
        let dir = std::env::temp_dir().join(format!("ddisasm-full-test-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("x.facts");
        std::fs::write(&path, "5\t[RSP, -8]\tNONE\n5\t[RSP, -8]\tNONE\n1\t[RBP, 3]\tRAX\n").unwrap();
        let mut interner = Interner::default();
        let rows = read_facts(
            &path,
            3,
            |row| Ok((row.unsigned(0)?, row.record(1)?.0, row.record(1)?.1, row.symbol(2)?)),
            &mut interner,
        )
        .unwrap();
        assert_eq!(rows.len(), 2);
        let names: Vec<_> = rows.iter().map(|r| (r.0, interner.name(r.1), r.2, interner.name(r.3))).collect();
        assert_eq!(names, [(1, "RBP", 3, "RAX"), (5, "RSP", -8, "NONE")]);
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn parallel_reads_assign_first_sight_identities_and_locate_bad_rows() {
        let dir = std::env::temp_dir().join(format!("ddisasm-full-order-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("x.facts");
        let name = |i: usize| format!("n{}", i * 7919 % 4001);
        let lines = 60_000;
        let text: String = (0..lines).map(|i| format!("{i}\t{}\t[{}, -8]\n", name(i), name(i + 13))).collect();
        std::fs::write(&path, &text).unwrap();
        let mut expected = Interner::default();
        expected.intern("n5");
        for i in 0..lines {
            expected.intern(&name(i));
            expected.intern(&name(i + 13));
        }
        let mut interner = Interner::default();
        interner.intern("n5");
        let rows =
            read_facts(&path, 3, |row| Ok((row.unsigned(0)?, row.symbol(1)?, row.record(2)?.0)), &mut interner).unwrap();
        assert_eq!(interner.names, expected.names);
        assert_eq!(rows.len(), lines);
        assert!(rows.iter().all(|&(i, a, b)| interner.name(a) == name(i as usize) && interner.name(b) == name(i as usize + 13)));

        std::fs::write(&path, text.replacen("\n50000\t", "\nfifty\t", 1)).unwrap();
        let error = read_facts(&path, 3, |row| Ok((row.unsigned(0)?, row.symbol(1)?)), &mut Interner::default()).unwrap_err();
        assert!(error.to_string().contains("x.facts:50001: column 0"), "{error}");
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn inputs_encode_through_the_static_dictionary_and_decode_back() {
        let extremes = [(0, 1, u64::MAX, i64::MIN), (8, 8, 1 << 40, -(1 << 40)), (9, 4, 7, -7)];
        let facts = Facts { r_mem: extremes.to_vec(), r_arch_move_reg_imm: vec![(3, 0, i64::MAX, 1)], ..Facts::default() };
        let (coded, words) = encode_inputs(facts).unwrap();
        assert_eq!(words.static_words(), [2, 2]);
        let decoded: Vec<_> = coded
            .r_mem
            .iter()
            .map(|r| (words.dec_u(r.0), words.dec_u(r.1), words.dec_u(r.2), words.dec_n(r.3)))
            .collect();
        assert_eq!(decoded, extremes);
        assert_eq!(coded.r_mem[2], (9, 4, 7, -7));
        assert_eq!(words.dec_n(coded.r_arch_move_reg_imm[0].2), i64::MAX);
    }
}
