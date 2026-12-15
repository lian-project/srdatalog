//! DESIGN contract8-doop-interner
//! Owns process-global first-sight codes; IStr Ord is code order, not string order (contract 8 §10).
//! Sources: doc/STORAGE.md §10; Data Blocks §3.3 (local dictionaries require cross-domain translation).
//! Parallel readers may only propose new symbols. Publish in file, row and field order;
//! racing independent calls to sym() still have no deterministic relative order.
//! Query constant lookup must not be confused with inserting symbols at invocation preparation.

use ahash::RandomState;
use hashbrown::{HashTable, hash_table::Entry};
use rayon::prelude::*;
use std::sync::{
    Arc, LazyLock, RwLock,
    atomic::{AtomicUsize, Ordering},
};

/// Number of interned symbols, for code validation without the dictionary lock.
static INTERNED: AtomicUsize = AtomicUsize::new(0);

/// Process-global string identity, shared by both engines and all input columns.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct IStr(u32);

impl IStr {
    /// Returns this symbol's process-global dictionary code.
    pub fn code(self) -> u32 {
        self.0
    }

    /// Restores a code from this process's dictionary.
    ///
    /// Panics if the code has never been interned.
    // Code restoration retains IStr's identity representation; it does not resolve dictionary strings.
    #[inline]
    pub fn from_code(code: u32) -> Self {
        assert!(
            (code as usize) < INTERNED.load(Ordering::Acquire),
            "symbol code {code} has never been interned"
        );
        Self(code)
    }
}

/// PS-After: degree statistics compare values for equality only, and the code
/// of a symbol is injective.
#[cfg(feature = "planner-calibration")]
impl cq_storage::statistics::collection::CalibrationCell for IStr {
    fn calibration_value(&self) -> cq_storage::statistics::collection::ScalarValue<'_> {
        cq_storage::statistics::collection::ScalarValue::Symbol(u64::from(self.0))
    }
}

/// IStr's Ord is code order, so its code is a total injective
/// order-preserving ordinal: one-column key sets record dense membership
/// (STR-AdaptiveMembership), whose bitmap is indexed by this code.
impl cq_storage::OrderKey for IStr {
    type Ordinal = u64;

    #[inline]
    fn ordinal(&self) -> u64 {
        u64::from(self.0)
    }
}

const SHARDS: usize = 8;
const SYMBOL_BLOCK: usize = 2048;
type Index = [HashTable<(u64, IStr)>; SHARDS];

fn shard(hash: u64) -> usize {
    // Leave the bucket bits and hashbrown's high control bits independent.
    (hash >> 40) as usize & (SHARDS - 1)
}

// Retain the hash, not another Arc. Growing the table must not walk all the
// strings again, and workers can pass their hashes to the ordered publisher.
#[derive(Default)]
pub(crate) struct Interner {
    hash: RandomState,
    ids: Index,
    strings: Vec<Arc<str>>,
}

pub(crate) fn interner() -> &'static RwLock<Interner> {
    static INTERNER: LazyLock<RwLock<Interner>> = LazyLock::new(RwLock::default);
    &INTERNER
}

impl Interner {
    #[inline]
    fn lookup(&self, hash: u64, text: &str) -> Option<IStr> {
        self.ids[shard(hash)]
            .find(hash, |&(h, id)| {
                h == hash && self.strings[id.0 as usize].as_ref() == text
            })
            .map(|entry| entry.1)
    }

    fn resolve(&mut self, hash: u64, text: impl AsRef<str> + Into<Arc<str>>) -> IStr {
        match self.ids[shard(hash)].entry(
            hash,
            |&(h, id)| h == hash && self.strings[id.0 as usize].as_ref() == text.as_ref(),
            |entry| entry.0,
        ) {
            Entry::Occupied(entry) => entry.get().1,
            Entry::Vacant(entry) => {
                let id =
                    IStr(u32::try_from(self.strings.len()).expect("u32 symbol space exhausted"));
                self.strings.push(text.into());
                entry.insert((hash, id));
                id
            }
        }
    }

    pub(crate) fn intern(&mut self, text: &str) -> IStr {
        let before = self.strings.len();
        let id = self.resolve(self.hash.hash_one(text), text);
        if self.strings.len() != before {
            INTERNED.store(self.strings.len(), Ordering::Release);
        }
        id
    }
}

/// Private to one parser chunk. Codes below `base` were already published.
/// Higher codes never leave the loader without translation.
pub(crate) struct Proposed {
    pub base: usize,
    values: Vec<(u64, Arc<str>)>,
}

impl Proposed {
    pub fn collect<'a, T>(parse: impl FnOnce(&mut dyn FnMut(&'a str) -> IStr) -> T) -> (Self, T) {
        let ids = interner().read().expect("string interner poisoned");
        let base = ids.strings.len();
        let mut values = Vec::<(u64, Arc<str>)>::new();
        let mut local = HashTable::<usize>::new();
        let result = parse(&mut |text| {
            let hash = ids.hash.hash_one(text);
            if let Some(id) = ids.lookup(hash, text) {
                return id;
            }
            let index = match local.find(hash, |&i| values[i].1.as_ref() == text) {
                Some(&i) => i,
                None => {
                    let i = values.len();
                    // Allocate and copy at the worker while the bytes are hot,
                    // not during the serial first-sight assignment.
                    values.push((hash, Arc::from(text)));
                    local.insert_unique(hash, i, |&j| values[j].0);
                    i
                }
            };
            IStr(u32::try_from(base + index).expect("u32 symbol space exhausted"))
        });
        (Self { base, values }, result)
    }

    pub fn publish(self, ids: &mut Interner) -> Vec<IStr> {
        if self.values.is_empty() {
            return Vec::new();
        }
        let codes = self
            .values
            .into_iter()
            .map(|(hash, text)| ids.resolve(hash, text))
            .collect();
        INTERNED.store(ids.strings.len(), Ordering::Release);
        codes
    }
}

type Missing = (usize, u64, Arc<str>);

/// Build the expanded index off-lock. Ordered prefix sums give each worker
/// its final ID range. A repeated hash (even a true collision) abandons the
/// speculative index; the ordinary writer compares the actual strings.
fn expanded_index(base: usize, blocks: &[Vec<Missing>], count: usize) -> Option<Index> {
    if count < 32768 || count < base / 2 {
        return None;
    }
    let mut next = base;
    let starts: Vec<_> = blocks
        .iter()
        .map(|block| {
            let offset = next;
            next += block.len();
            offset
        })
        .collect();
    let mut index = Index::default();
    index
        .par_iter_mut()
        .enumerate()
        .try_for_each(|(s, table)| {
            let ids = interner().read().expect("string interner poisoned");
            let old = &ids.ids[s];
            table.reserve(old.len() + count / SHARDS, |entry| entry.0);
            for &(hash, id) in old.iter() {
                table.insert_unique(hash, (hash, id), |entry| entry.0);
            }
            drop(ids);
            for (block, &start) in blocks.iter().zip(&starts) {
                for (i, &(_, hash, _)) in block.iter().enumerate() {
                    if shard(hash) != s {
                        continue;
                    }
                    let Entry::Vacant(slot) =
                        table.entry(hash, |entry| entry.0 == hash, |entry| entry.0)
                    else {
                        return None;
                    };
                    slot.insert((hash, IStr(u32::try_from(start + i).ok()?)));
                }
            }
            Some(())
        })?;
    Some(index)
}

/// Translate the next dictionary segment, accounting for program literals
/// and all earlier files. A snapshot code is never a process-global ID.
pub(crate) fn publish_strings(strings: &[&str], parallel: bool) -> Vec<IStr> {
    if !parallel || strings.len() < 4096 || rayon::current_num_threads() == 1 {
        let mut ids = interner().write().expect("string interner poisoned");
        return strings.iter().map(|text| ids.intern(text)).collect();
    }
    // Unlike raw TSV, the encoded stream already groups distinct symbols.
    // Probe existing IDs and allocate only missing strings in parallel. Keep
    // the writer out of Rayon: nested loads can run on the same worker pool.
    let base = INTERNED.load(Ordering::Acquire);
    let mut codes = vec![IStr(0); strings.len()];
    let blocks: Vec<_> = strings
        .par_chunks(SYMBOL_BLOCK)
        .zip(codes.par_chunks_mut(SYMBOL_BLOCK))
        .map(|(words, out)| {
            let ids = interner().read().expect("string interner poisoned");
            let mut missing = Vec::new();
            for (i, &word) in words.iter().enumerate() {
                let hash = ids.hash.hash_one(word);
                if let Some(id) = ids.lookup(hash, word) {
                    out[i] = id;
                } else {
                    missing.push((i, hash, Arc::<str>::from(word)));
                }
            }
            missing
        })
        .collect();
    let count = blocks.iter().map(Vec::len).sum();
    if count != 0 {
        let index = expanded_index(base, &blocks, count);
        let mut ids = interner().write().expect("string interner poisoned");
        ids.strings.reserve(count);
        // The dictionary is append-only. A changed length invalidates the
        // tentative IDs, never an existing hit recorded by a reader.
        let index = index.filter(|_| base == ids.strings.len());
        for (block, out) in blocks.into_iter().zip(codes.chunks_mut(SYMBOL_BLOCK)) {
            for (i, hash, word) in block {
                out[i] = if index.is_some() {
                    let id = IStr(ids.strings.len() as u32);
                    ids.strings.push(word);
                    id
                } else {
                    ids.resolve(hash, word)
                };
            }
        }
        if let Some(index) = index {
            ids.ids = index;
        }
        INTERNED.store(ids.strings.len(), Ordering::Release);
    }
    codes
}

pub fn sym(value: &str) -> IStr {
    interner()
        .write()
        .expect("string interner poisoned")
        .intern(value)
}

/// Prepared after loading facts, before Datalog enters its first component.
/// Fields are public because `doop_engine!` expands in the caller's crate.
#[doc(hidden)]
pub struct RuleLiterals {
    pub string: IStr,
    pub abstract_modifier: IStr,
    pub base64_main: IStr,
    pub primitive_mgr_main: IStr,
    pub policy_parser_main: IStr,
    pub main_name: IStr,
    pub main_descriptor: IStr,
    pub public_modifier: IStr,
    pub static_modifier: IStr,
    pub object: IStr,
    pub cloneable: IStr,
    pub serializable: IStr,
    pub clinit: IStr,
    pub void_descriptor: IStr,
}

impl RuleLiterals {
    pub fn prepare() -> &'static Self {
        static LITERALS: LazyLock<RuleLiterals> = LazyLock::new(|| {
            let mut ids = interner().write().expect("string interner poisoned");
            // First occurrence in the authored rules. Preserve input IDs; append
            // only missing literals, even when the seed which uses one is empty.
            RuleLiterals {
                string: ids.intern("java.lang.String"),
                abstract_modifier: ids.intern("abstract"),
                base64_main: ids.intern("<java.util.prefs.Base64: void main(java.lang.String[])>"),
                primitive_mgr_main: ids.intern(
                    "<sun.java2d.loops.GraphicsPrimitiveMgr: void main(java.lang.String[])>",
                ),
                policy_parser_main: ids
                    .intern("<sun.security.provider.PolicyParser: void main(java.lang.String[])>"),
                main_name: ids.intern("main"),
                main_descriptor: ids.intern("void(java.lang.String[])"),
                public_modifier: ids.intern("public"),
                static_modifier: ids.intern("static"),
                object: ids.intern("java.lang.Object"),
                cloneable: ids.intern("java.lang.Cloneable"),
                serializable: ids.intern("java.io.Serializable"),
                clinit: ids.intern("<clinit>"),
                void_descriptor: ids.intern("void()"),
            }
        });
        &LITERALS
    }
}

// DECODE ?: res resolves dictionary strings for opaque descriptor computations and diagnostics; generic callers have no single boundary.
pub fn res(value: IStr) -> Arc<str> {
    Arc::clone(&interner().read().expect("string interner poisoned").strings[value.0 as usize])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn global_identity_and_cat() {
        let id = sym("void");
        assert_eq!(id, sym("void"));
        assert_ne!(id, sym("int"));
        // DECODE P: global_identity_and_cat exposes the resolved symbol only to its diagnostic string assertion.
        assert_eq!(&*res(id), "void");
        // DECODE R: this diagnostic format! reads resolved text to compute a new descriptor, not to reorganize unchanged codes.
        assert_eq!(sym(&format!("{}({})", res(id), "int")), sym("void(int)"));
        assert_eq!(IStr::from_code(id.code()), id);
    }

    #[test]
    fn expanded_index_keeps_existing_codes_and_all_new_lookups() {
        let literal = sym("expanded/literal");
        let words: Vec<_> = (0..65537).map(|i| format!("expanded/{i}")).collect();
        let mut texts: Vec<_> = words.iter().map(String::as_str).collect();
        texts[520] = "expanded/literal";
        let ids = publish_strings(&texts, true);
        assert_eq!(ids[520], literal);
        assert!(ids[521..].windows(2).all(|pair| pair[0] < pair[1]));
        for (text, id) in texts.into_iter().zip(ids) {
            assert_eq!(sym(text), id);
        }
    }

    #[test]
    fn concurrent_publication_aliases_literals_and_cross_block_duplicates() {
        let first = sym("publish/literal");
        let mut words: Vec<_> = (0..40000).map(|i| format!("publish/{i}")).collect();
        words[77] = "publish/literal".into();
        words[7000] = words[2].clone();
        let texts: Vec<_> = words.iter().map(String::as_str).collect();
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(3)
            .build()
            .unwrap();
        let (a, b) = pool.install(|| {
            rayon::join(
                || publish_strings(&texts, true),
                || publish_strings(&texts, true),
            )
        });
        assert_eq!(a, b);
        assert_eq!(a[77], first);
        assert_eq!(a[7000], a[2]);
        assert!(a[76] < a[78] && a[78] < a[6999] && a[6999] < a[7001]);
        assert_eq!(publish_strings(&texts, false), a);
        for (code, word) in a.into_iter().zip(words) {
            // DECODE P: confirm IDs still resolve to the source field.
            assert_eq!(&*res(IStr::from_code(code.code())), word);
        }
    }

    #[test]
    fn unknown_code_does_not_poison_interner() {
        assert!(std::panic::catch_unwind(|| IStr::from_code(u32::MAX)).is_err());
        // DECODE P: unknown_code_does_not_poison_interner publishes resolved text to its recovery assertion.
        assert_eq!(&*res(sym("still usable")), "still usable");
    }
}
