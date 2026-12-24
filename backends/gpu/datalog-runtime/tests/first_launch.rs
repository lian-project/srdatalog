//! A first launch must find room for the rows its inputs suggest, whichever
//! way its writer asks: a shared head, or a lease of its own.
use gpu_datalog_runtime::first_launch::{Waiting, reserve};
use gpu_relational_runtime::{CandidateArena, EpochCut, EpochMember, Packing, Pool, RadixDirectoryRun, RadixDirectoryRunParams, Result};

#[test]
fn writers_find_the_room_without_asking_for_it() -> Result<()> {
    let pool = Pool::new(0, 0, 0)?;
    let cut = EpochCut::new(pool.clone(), &[EpochMember::Head])?;
    let mut arena = CandidateArena::new(pool.clone());
    let narrow = Packing::new(&[32, 32])?;
    arena.begin_head(&cut, 0, narrow.clone(), 0)?;
    assert_eq!(arena.head_capacity(), 0, "without room the first launch only counts");

    for packing in [narrow, Packing::new(&[32, 32, 32, 32])?, Packing::new(&[64, 64, 64])?] {
        let row = packing.word_bits() as usize / 8;
        let large = (24 << 20) / row;
        let mut arena = CandidateArena::new(pool.clone());
        reserve(&mut arena, &packing, 0, 1, "test")?;
        assert_eq!(arena.retained_buffers(), 0, "no input rows, no room");
        reserve(&mut arena, &packing, 3, 1, "test")?;
        assert_eq!(arena.reserve(packing.clone(), 0)?.capacity(), (8 << 20) / row);
        // A larger request replaces the idle slot. The lease of a writer that
        // already runs keeps its own.
        reserve(&mut arena, &packing, large, 1, "test")?;
        assert_eq!(arena.retained_buffers(), 1);
        let running = arena.reserve(packing.clone(), 0)?;
        assert_eq!(running.capacity(), large);
        reserve(&mut arena, &packing, 2 * large, 1, "test")?;
        assert_eq!(arena.reserve(packing.clone(), 0)?.capacity(), 2 * large);
        // Two idle slots now. A smaller need must not hand out the wrong one.
        drop(running);
        reserve(&mut arena, &packing, large / 2, 1, "test")?;
        assert_eq!((arena.retained_buffers(), arena.reserve(packing.clone(), 0)?.capacity()), (1, large / 2));

        // An absurd guess stays a slot the arena can keep, on any device.
        let mut arena = CandidateArena::new(pool.clone());
        let given = reserve(&mut arena, &packing, usize::MAX, 1, "test")?;
        assert_eq!((arena.retained_buffers(), arena.in_use_bytes()), (1, 0), "the arena kept the slot");
        assert!(given >= 8 << 20 && arena.allocated_bytes() >= given);
        reserve(&mut arena, &packing, usize::MAX, 1 << 40, "test")?;
        assert_eq!(arena.allocated_bytes(), (8 << 20) / row * row, "one of very many writers");
        reserve(&mut arena, &packing, usize::MAX, 1, "test")?;
        let cut = EpochCut::new(pool.clone(), &[EpochMember::Head])?;
        arena.begin_head(&cut, 0, packing.clone(), 0)?;
        assert!(arena.head_capacity() >= (8 << 20) / row);
    }
    Ok(())
}

/// The arenas of a stratum share one limit on the room they keep. Alone each of
/// them would stay below it. An arena that was given nothing keeps its slot.
#[test]
fn arenas_return_the_room_they_were_given_together() -> Result<()> {
    let pool = Pool::new(0, 0, 0)?;
    let packing = Packing::new(&[32, 32])?;
    let mut arenas: Vec<_> = (0..4).map(|_| CandidateArena::new(pool.clone())).collect();
    let mut waiting = Waiting::new(4, 4);
    let kept = |arenas: &[CandidateArena]| arenas.iter().map(CandidateArena::retained_buffers).collect::<Vec<_>>();
    // Arena 3 reserved by its counts. No writer of it is new.
    drop(arenas[3].reserve(packing.clone(), (200 << 20) / 8)?);
    let mut round = |arenas: &mut [CandidateArena], given: &[usize]| -> Result<()> {
        for &index in given {
            assert!(waiting.first(index));
            waiting.reserve(index, &mut arenas[index], &packing, (60 << 20) / 8, 1, "test")?;
        }
        let mut all: Vec<_> = arenas.iter_mut().collect();
        waiting.settle(&mut all);
        Ok(())
    };
    round(&mut arenas, &[0, 1])?;
    assert_eq!(kept(&arenas), [1, 1, 0, 1], "120 MiB given");
    round(&mut arenas, &[])?;
    assert_eq!(kept(&arenas), [1, 1, 0, 1], "a round that gave nothing settles nothing");
    // A running writer keeps its slot; the idle ones go.
    let running = arenas[0].reserve(packing.clone(), 0)?;
    round(&mut arenas, &[2])?;
    assert_eq!(kept(&arenas), [1, 0, 0, 1], "180 MiB given");
    drop(running);
    Ok(())
}

/// With room, a first launch reaches the shortcut that admits a small result at
/// the writer's own cut. A writer whose intermediate store missed its capacity
/// reports a count over partial inputs. The admission cannot tell it from a
/// complete small result, so the printed round must drop what it admitted when
/// `finish_private` asks for the writer to run again.
#[test]
fn a_partial_attempt_looks_like_a_small_result_to_its_admission() -> Result<()> {
    let pool = Pool::new(0, 0, 0)?;
    let packing = Packing::new(&[32, 32])?;
    let params = RadixDirectoryRunParams { ratio: 2, radix_bits: 0, merge_tile_rows: 32, block_threads: 256 };
    let set = RadixDirectoryRun::<u64, u64, ()>::new_set(pool.clone(), params, packing.bits())?;
    let cut = EpochCut::with_small_admission(pool.clone(), EpochMember::Private)?;
    let mut arena = CandidateArena::new(pool.clone());
    reserve(&mut arena, &packing, 1, 1, "test")?;
    arena.begin_private(&cut, 0)?;
    let header = arena.private_result().expect("a writer that joins the cut");
    // Rows, then the word that reports a missed store, then the failure word.
    let words = [0u32, 1, 0, 0, 0, 0, 0, 0];
    // SAFETY: the header has eight words, and the copy ends before `words` does.
    unsafe {
        cuda_core::simt::memory::memcpy_htod_async(
            header as u64, words.as_ptr(), size_of_val(&words), pool.stream().cu_stream())?;
    }
    pool.stream().synchronize()?;
    let lease = arena.hole(0).reserve(packing.clone(), 0)?;
    // SAFETY: the attempt is never published.
    unsafe { arena.park_private(lease, Vec::new(), None)? };
    // SAFETY: the parked writer reports no rows to read.
    let (_, seen) = unsafe { set.try_admit_writer(&cut, &arena, &packing, None)? }.expect("a small lease");
    assert_eq!(cut.record(&seen, 0), (0, false), "no failure to see");
    assert_eq!(cut.admitted_counts(&seen)?, (0, 0), "an empty result was admitted");
    // SAFETY: this is the parked writer's own record.
    assert!(unsafe { arena.finish_private(cut.private_record(&seen, 0))? }.is_none(), "and yet it must run again");
    Ok(())
}
