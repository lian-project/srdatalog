//! Distance is a private enumeration dimension, never a published column.
//! Distance probes use a warp. A joined walk takes one witness per hop
//! and may advance farther than one warp; neither enumerates all witnesses.
use crate::{bitvector_closure, walk_policy::Policy};
use cuda_device::device;
pub use cq_word::MISSING;
use gpu_relational_runtime::{
    Buffer, RadixDirectoryRun, RadixLayoutView, Result, SortedBatch, Word,
    radix_directory_run::device::{encode_prefix, interval, run},
    word::DeviceWords,
};

#[derive(Clone, Copy)]
#[repr(transparent)]
pub struct Dictionary(pub DeviceWords);
// SAFETY: a DeviceWords contains only device pointers and integers. The
// evaluation owns its dictionary through the last publication.
unsafe impl cuda_core::DeviceCopy for Dictionary {}

/// # Safety
/// `key` is in `view`'s packing, and `column` is a physical field of it.
#[device]
pub unsafe fn field<W: Word>(view: RadixLayoutView<W, u64>, key: W, column: usize) -> i64 {
    let f = unsafe { *view.fields.add(column) };
    let bits = key.extract(f.shift, f.bits);
    if f.signed != 0 { bits.wrapping_sub(1u64 << (f.bits - 1)) as i64 } else { bits as i64 }
}

/// Choose one row in an equality interval, or the predecessor of a bound
/// on the first column. This is *not* an existence test for a whole join:
/// every residual condition must still hold on this very row. A missed
/// alternative shortens the prefix but cannot suppress ordinary evaluation.
/// # Safety
/// All views are live full key sets. `prefix` holds `width` fields, in order.
#[device]
pub unsafe fn witness<W: Word>(
    view: RadixLayoutView<W, u64>, prefix: *const i64, width: u32, predecessor: bool,
) -> (u32, u64) {
    unsafe {
        let (low, high, fits) = encode_prefix(view, prefix, width);
        let mut r = 0;
        while fits && r < view.keys.run_count {
            let keys = run(view.keys, r);
            // Let the provider bound both endpoints (including packed
            // leaves). A predecessor is the last key <= the padded high.
            let (first, last) = interval(keys, if predecessor { W::zero() } else { low }, high);
            if first < last { return (r, if predecessor { last - 1 } else { first }); }
            r += 1;
        }
        (view.keys.run_count, 0)
    }
}

thread_local! {
    static SUPPRESSED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static JOINED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Opt into speculative walks over a join for one evaluation. Never mutate
/// process-wide environment settings between resident trials.
pub fn with_joined_walks<R>(evaluate: impl FnOnce() -> R) -> R {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) { JOINED.set(self.0); }
    }
    let _restore = Restore(JOINED.replace(true));
    evaluate()
}

pub fn joined_walks() -> bool { JOINED.get() }

/// Disable distance probes for an evaluation on this thread, without
/// changing other recursion policies or the process environment.
pub fn without_prefix<R>(evaluate: impl FnOnce() -> R) -> R {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) { SUPPRESSED.set(self.0); }
    }
    let _restore = Restore(SUPPRESSED.replace(true));
    evaluate()
}

/// A module is shared across publications, never the current input views.
pub struct Expansion<M> {
    policy: Policy,
    joined: bool,
    module: Option<M>,
    enabled: bool,
}

impl<M> Default for Expansion<M> {
    fn default() -> Self {
        let off = Some(std::ffi::OsStr::new("0"));
        Self {
            policy: Policy::default(),
            joined: false,
            module: None,
            enabled: !SUPPRESSED.get()
                && std::env::var_os("GPU_DATALOG_PREFIX").as_deref() != off
                && std::env::var_os("GPU_DATALOG_WALK").as_deref() != off
                && bitvector_closure::Strategy::select(true) == bitvector_closure::Strategy::Adaptive,
        }
    }
}

impl<M> Expansion<M> {
    pub fn for_branch(joined: bool) -> Self {
        Self { joined, ..Self::default() }
    }

    /// # Safety
    /// The launch copies each seed, then appends only proven consequences
    /// in the same packing, counting at most `budget` extras per seed. All
    /// operations use the publication stream and its context.
    pub unsafe fn publish<W: Word>(
        &mut self, state: &RadixDirectoryRun<W, u64, ()>, fresh: SortedBatch<W>,
        round: usize, name: &str,
        load: impl FnOnce() -> Result<M>,
        launch: impl FnOnce(&M, *const W, usize, u32, *mut W, *mut u32) -> Result<()>,
    ) -> Result<SortedBatch<W>> {
        let n = fresh.len();
        if !self.enabled { return Ok(fresh); }
        let budget = if self.joined {
            self.policy.joined(round, n)
        } else {
            self.policy.prefix(round, n)
        };
        if budget == 0 { return Ok(fresh); }
        let module = match &mut self.module {
            Some(m) => m,
            slot @ None => slot.insert(load()?),
        };
        let pool = state.pool();
        let out = unsafe { Buffer::<W>::uninitialized(pool.clone(), n * (budget + 1))? };
        let added = Buffer::<u32>::zeroed(pool.clone(), 1)?;
        launch(module, fresh.buffer().ptr(), n, budget as u32, out.ptr(), added.ptr())?;
        let count = added.to_host()?[0] as usize;
        gpu_relational_runtime::record_readback();
        let result = if count == 0 { fresh } else { unsafe { state.fresh(&out, n + count)? } };
        let extra = result.len() - n;
        self.policy.feedback(n, extra);
        if bitvector_closure::trace() {
            eprintln!("gpu_datalog_prefix\trelation={name}\tround={round}\tbudget={budget}\tseeds={n}\textra={extra}");
        }
        Ok(result)
    }
}
