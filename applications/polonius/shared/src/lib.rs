//! polonius-engine 0.13.0 `Algorithm::Naive`, as the corrected Soufflé
//! transcription `design-notes/polonius/semantics/polonius_naive.dl`.
//!
//! The shared crate owns the facts, the results, the loader, the reference
//! digests and the program macro [`polonius_engine!`]; engine crates
//! instantiate the macro with their pipeline. Every column is a `u32` id in
//! rustc column order (the order of the `.dl` declarations).

#![allow(non_snake_case)]

pub mod loader;
pub mod mini_engine;

use sha2::{Digest as _, Sha256};
use std::{fmt::Write as _, path::Path};

/// A fact or result row: a tuple of `u32` in rustc column order.
pub trait Row: Copy + Ord + Send {
    const ARITY: usize;
    fn from_slice(values: &[u32]) -> Self;
    fn write_le(&self, out: &mut Vec<u8>);
}

impl Row for (u32,) {
    const ARITY: usize = 1;
    fn from_slice(values: &[u32]) -> Self {
        (values[0],)
    }
    fn write_le(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.0.to_le_bytes());
    }
}

impl Row for (u32, u32) {
    const ARITY: usize = 2;
    fn from_slice(values: &[u32]) -> Self {
        (values[0], values[1])
    }
    fn write_le(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.0.to_le_bytes());
        out.extend_from_slice(&self.1.to_le_bytes());
    }
}

impl Row for (u32, u32, u32) {
    const ARITY: usize = 3;
    fn from_slice(values: &[u32]) -> Self {
        (values[0], values[1], values[2])
    }
    fn write_le(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.0.to_le_bytes());
        out.extend_from_slice(&self.1.to_le_bytes());
        out.extend_from_slice(&self.2.to_le_bytes());
    }
}

/// `relation\tcount\tsha256`: SHA-256 over the relation's distinct rows,
/// sorted lexicographically, each row as concatenated little-endian `u32`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RelationDigest {
    pub relation: String,
    pub count: usize,
    pub sha256: String,
}

/// Host checks run on at most 12 threads (the shared-machine budget).
static POOL: std::sync::LazyLock<rayon::ThreadPool> = std::sync::LazyLock::new(|| {
    rayon::ThreadPoolBuilder::new().num_threads(12).build().expect("check thread pool")
});

/// Sort and deduplicate `rows` in place; returns the number of duplicates removed.
pub fn normalize<R: Row>(rows: &mut Vec<R>) -> usize {
    use rayon::slice::ParallelSliceMut;
    POOL.install(|| rows.par_sort_unstable());
    let before = rows.len();
    rows.dedup();
    before - rows.len()
}

/// Digest of rows already normalized by [`normalize`].
pub fn digest<R: Row>(relation: &str, rows: &[R]) -> RelationDigest {
    let mut hasher = Sha256::new();
    let mut buffer = Vec::with_capacity(1 << 20);
    for row in rows {
        row.write_le(&mut buffer);
        if buffer.len() >= (1 << 20) - 16 {
            hasher.update(&buffer);
            buffer.clear();
        }
    }
    hasher.update(&buffer);
    let mut sha256 = String::with_capacity(64);
    for byte in hasher.finalize() {
        write!(sha256, "{byte:02x}").unwrap();
    }
    RelationDigest { relation: relation.to_owned(), count: rows.len(), sha256 }
}

/// Parse a `relation\tcount\tsha256` file.
pub fn read_digests(path: &Path) -> Result<Vec<RelationDigest>, String> {
    let text = std::fs::read_to_string(path).map_err(|error| format!("{}: {error}", path.display()))?;
    text.lines()
        .filter(|line| !line.trim().is_empty() && !line.starts_with('#'))
        .map(|line| {
            let fields: Vec<&str> = line.split('\t').collect();
            let [relation, count, sha256] = fields[..] else {
                return Err(format!("{}: malformed line {line:?}", path.display()));
            };
            Ok(RelationDigest {
                relation: relation.to_owned(),
                count: count.parse().map_err(|error| format!("{line:?}: {error}"))?,
                sha256: sha256.to_owned(),
            })
        })
        .collect()
}

pub fn write_digests(path: &Path, digests: &[RelationDigest]) -> std::io::Result<()> {
    let mut text = String::new();
    for digest in digests {
        writeln!(text, "{}\t{}\t{}", digest.relation, digest.count, digest.sha256).unwrap();
    }
    std::fs::write(path, text)
}

/// Every reference relation must be present with equal count and digest.
/// Returns the number of relations compared, or the list of mismatches.
pub fn check_digests(actual: &[RelationDigest], expected: &[RelationDigest]) -> Result<usize, String> {
    let mut errors = Vec::new();
    for reference in expected {
        match actual.iter().find(|digest| digest.relation == reference.relation) {
            None => errors.push(format!("{}: missing", reference.relation)),
            Some(digest) if digest != reference => errors.push(format!(
                "{}: count {} sha256 {} versus reference count {} sha256 {}",
                reference.relation, digest.count, digest.sha256, reference.count, reference.sha256
            )),
            Some(_) => {}
        }
    }
    if errors.is_empty() { Ok(expected.len()) } else { Err(errors.join("\n")) }
}

/// The body guard's `(id, body)` maps (see [`loader`]).
#[derive(Clone, Default)]
pub struct Bodies {
    pub point_body: Vec<(u32, u32)>,
    pub origin_body: Vec<(u32, u32)>,
}

macro_rules! relations {
    (
        inputs { $($input:ident : $input_row:ty = $file:literal),+ $(,)? }
        outputs { $($output:ident : $output_row:ty),+ $(,)? }
    ) => {
        /// The 18 EDB relations in rustc column order, each a set.
        #[derive(Clone, Default)]
        pub struct Facts {
            $(pub $input: Vec<$input_row>,)+
        }

        /// The 22 IDB relations in rustc column order.
        #[derive(Default)]
        pub struct Results {
            $(pub $output: Vec<$output_row>,)+
        }

        impl Facts {
            /// `(relation, file stem, arity)` of every input.
            pub const INPUTS: &'static [(&'static str, &'static str, usize)] =
                &[$((stringify!($input), $file, <$input_row as Row>::ARITY)),+];

            pub(crate) fn fill(
                read: &mut dyn FnMut(&'static str, usize) -> Result<Vec<u32>, String>,
            ) -> Result<Self, String> {
                let mut facts = Self::default();
                $(
                    let flat = read($file, <$input_row as Row>::ARITY)?;
                    facts.$input = flat
                        .chunks_exact(<$input_row as Row>::ARITY)
                        .map(<$input_row as Row>::from_slice)
                        .collect();
                    normalize(&mut facts.$input);
                )+
                Ok(facts)
            }

            pub fn rows(&self) -> usize {
                0 $(+ self.$input.len())+
            }

            pub fn counts(&self) -> Vec<(&'static str, usize)> {
                vec![$((stringify!($input), self.$input.len())),+]
            }
        }

        impl Results {
            pub const OUTPUTS: &'static [&'static str] = &[$(stringify!($output)),+];

            pub fn counts(&self) -> Vec<(&'static str, usize)> {
                vec![$((stringify!($output), self.$output.len())),+]
            }

            pub fn rows(&self) -> usize {
                0 $(+ self.$output.len())+
            }

            /// Sort every relation; returns the relations that held duplicate rows.
            pub fn normalize(&mut self) -> Vec<(&'static str, usize)> {
                let mut duplicates = Vec::new();
                $(
                    let removed = normalize(&mut self.$output);
                    if removed != 0 {
                        duplicates.push((stringify!($output), removed));
                    }
                )+
                duplicates
            }

            /// Digests of every relation; call [`Results::normalize`] first.
            pub fn digests(&self) -> Vec<RelationDigest> {
                let mut digests = vec![None; Self::OUTPUTS.len()];
                POOL.scope(|scope| {
                    let mut slots = digests.iter_mut();
                    $(
                        let slot = slots.next().unwrap();
                        let rows = &self.$output;
                        scope.spawn(move |_| *slot = Some(digest(stringify!($output), rows)));
                    )+
                });
                digests.into_iter().map(Option::unwrap).collect()
            }

            /// Exact set comparison of every relation; both sides are normalized first.
            pub fn compare(&mut self, other: &mut Self) -> Result<(), String> {
                self.normalize();
                other.normalize();
                let mut errors = Vec::new();
                $(
                    if self.$output != other.$output {
                        errors.push(format!(
                            "{}: {} versus {} rows",
                            stringify!($output),
                            self.$output.len(),
                            other.$output.len()
                        ));
                    }
                )+
                if errors.is_empty() { Ok(()) } else { Err(errors.join("\n")) }
            }
        }
    };
}

relations! {
    inputs {
        cfg_edge: (u32, u32) = "cfg_edge",
        subset_base: (u32, u32, u32) = "subset_base",
        loan_issued_at: (u32, u32, u32) = "loan_issued_at",
        universal_region: (u32,) = "universal_region",
        placeholder: (u32, u32) = "placeholder",
        known_placeholder_subset_input: (u32, u32) = "known_placeholder_subset",
        loan_killed_at: (u32, u32) = "loan_killed_at",
        loan_invalidated_at: (u32, u32) = "loan_invalidated_at",
        var_used_at: (u32, u32) = "var_used_at",
        var_defined_at: (u32, u32) = "var_defined_at",
        var_dropped_at: (u32, u32) = "var_dropped_at",
        use_of_var_derefs_origin: (u32, u32) = "use_of_var_derefs_origin",
        drop_of_var_derefs_origin: (u32, u32) = "drop_of_var_derefs_origin",
        child_path: (u32, u32) = "child_path",
        path_is_var: (u32, u32) = "path_is_var",
        path_moved_at_base: (u32, u32) = "path_moved_at_base",
        path_assigned_at_base: (u32, u32) = "path_assigned_at_base",
        path_accessed_at_base: (u32, u32) = "path_accessed_at_base",
    }
    outputs {
        ancestor_path: (u32, u32),
        path_moved_at: (u32, u32),
        path_assigned_at: (u32, u32),
        path_accessed_at: (u32, u32),
        path_begins_with_var: (u32, u32),
        path_maybe_initialized_on_exit: (u32, u32),
        path_maybe_uninitialized_on_exit: (u32, u32),
        var_maybe_partly_initialized_on_exit: (u32, u32),
        move_error: (u32, u32),
        var_maybe_partly_initialized_on_entry: (u32, u32),
        var_live_on_entry: (u32, u32),
        var_drop_live_on_entry: (u32, u32),
        origin_live_on_entry: (u32, u32),
        cfg_node: (u32,),
        placeholder_origin: (u32,),
        known_contains: (u32, u32),
        known_placeholder_subset: (u32, u32),
        subset: (u32, u32, u32),
        origin_contains_loan_on_entry: (u32, u32, u32),
        loan_live_at: (u32, u32),
        errors: (u32, u32),
        subset_error: (u32, u32, u32),
    }
}
