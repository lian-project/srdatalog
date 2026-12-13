//! DESIGN contract8-doop-interner
//! Owns process-global Mutex first-sight codes; IStr Ord is code order, not string order (contract 8 §10).
//! Sources: doc/STORAGE.md §10; Data Blocks §3.3 (local dictionaries require cross-domain translation).
//! DO NOT parallelize assignment as a codec-local tweak: stable/dense codes govern joins, routing and merges.
//! DO NOT claim lexical order or deterministic first-sight codes under concurrent interning.
//! Publication-point assignment/remapping is a measured direction for Plan P4, not today's implementation.
//! Query constant lookup must not be confused with inserting symbols at invocation preparation.

use ahash::AHashMap;
use std::sync::{
    Arc, LazyLock, Mutex,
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

#[derive(Default)]
struct Interner {
    ids: AHashMap<Arc<str>, IStr>,
    strings: Vec<Arc<str>>,
}

fn interner() -> &'static Mutex<Interner> {
    static INTERNER: LazyLock<Mutex<Interner>> = LazyLock::new(Mutex::default);
    &INTERNER
}

impl Interner {
    fn intern(&mut self, value: &str) -> IStr {
        if let Some(&id) = self.ids.get(value) {
            return id;
        }
        let id = IStr(u32::try_from(self.strings.len()).expect("u32 symbol space exhausted"));
        // One allocation per distinct string, shared by both lookup directions.
        let value: Arc<str> = Arc::from(value);
        self.strings.push(Arc::clone(&value));
        INTERNED.store(self.strings.len(), Ordering::Release);
        self.ids.insert(value, id);
        id
    }
}

pub fn sym(value: &str) -> IStr {
    interner().lock().expect("string interner poisoned").intern(value)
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
            let mut ids = interner().lock().expect("string interner poisoned");
            // First occurrence in the authored rules. Preserve input IDs; append
            // only missing literals, even when the seed which uses one is empty.
            RuleLiterals {
                string: ids.intern("java.lang.String"),
                abstract_modifier: ids.intern("abstract"),
                base64_main: ids.intern("<java.util.prefs.Base64: void main(java.lang.String[])>"),
                primitive_mgr_main: ids.intern("<sun.java2d.loops.GraphicsPrimitiveMgr: void main(java.lang.String[])>"),
                policy_parser_main: ids.intern("<sun.security.provider.PolicyParser: void main(java.lang.String[])>"),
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
    Arc::clone(&interner().lock().expect("string interner poisoned").strings[value.0 as usize])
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
    fn unknown_code_does_not_poison_interner() {
        assert!(std::panic::catch_unwind(|| IStr::from_code(u32::MAX)).is_err());
        // DECODE P: unknown_code_does_not_poison_interner publishes resolved text to its recovery assertion.
        assert_eq!(&*res(sym("still usable")), "still usable");
    }
}
