# firnfs

A formally verified, memory-first filesystem with ordered crash recovery.

## Status

Design stage. There is no code yet. This README records the decisions made so far and the ones still open.

## Guarantee

After a crash, the filesystem recovers to a state it actually passed through. Recent work may be lost. The surviving state is never a mix of old and new operations that did not exist at any one time.

Stated against the abstract model below: the durable state is always a prefix of the operation history.

## Design summary

- Memory is the primary copy. Every operation runs against an in-memory tree and returns without waiting for the device.
- The disk is a replica that trails memory. A background checkpointer writes the difference between two snapshots copy-on-write, then switches the root pointer.
- The in-memory tree uses immutable nodes with structure sharing, so taking a snapshot for a checkpoint is O(1).
- Crash states exist only at checkpoint (epoch) boundaries. Inside an epoch, writeback order is free, and work that cancels out (temp files, repeated overwrites) never reaches the device.
- File data can be written early to free blocks. Blocks that nothing references are invisible to recovery.

## Abstract model

```
Meta  = { mode, uid, gid, mtime }
Obj   = File { data: Seq<Byte>, meta }
      | Dir  { ents: Name -> Ino, meta }
Tree  = { objs: Ino -> Obj, root: Ino }

State = { dur:  Tree          -- survives a crash
          pend: Seq<Op>       -- applied, not yet durable
          pins: Handle -> Ino }   -- open files

cur(s) = fold(apply, s.dur, s.pend)
```

Transitions:

```
mutate(o):  if apply(cur, o) = Err(e): return e, state unchanged
            else pend' = pend ++ [o]

query(q):   answered from cur, no state change

flush(k):   internal, any time, 1 <= k <= |pend|
            dur'  = fold(apply, dur, pend[..k])
            pend' = pend[k..]

crash:      dur'  = reachable(dur)
            pend' = []
            pins' = {}
```

A failed flush is treated as a crash (fail-stop).

Well-formedness, preserved by every `apply`:

- `root` is a directory, and every directory entry points to an existing object.
- Every reachable non-root inode has exactly one parent and name.
- An unreachable inode exists only while an open handle pins it.

## Durability modes

Ordering holds in both modes. They differ only in when `fsync` returns.

- `strict`: `fsync` returns once everything before the call is durable. The cost is a wait for the current epoch to commit.
- `relaxed`: `fsync` returns immediately. A crash can lose up to one epoch of acknowledged work.

Programs that need an honest barrier can use three extra calls:

```
seq()      -> number of the last applied operation
durable()  -> current durable watermark
wait(seq)  -> block until watermark >= seq
```

Relaxed mode is unsafe for programs that acknowledge something to another machine after `fsync`, for example a consensus node or a mail server. It has to be an explicit mount choice.

## Compatibility with Linux

firnfs is meant to mount like a normal filesystem. It does not aim for POSIX conformance. Known differences:

- No hard links.
- No atime.
- Shared writable `mmap` gets page-granular writes at writeback time, with no atomicity.
- Permission checks are left to the VFS.
- File locks are out of scope.
- A write larger than a fixed bound is split into consecutive atomic operations, so a crash can expose a prefix of a very large write.

Stronger than typical Linux filesystems:

- Every operation is crash-atomic, including multi-block writes.
- Write-then-rename is crash-safe without `fsync`.
- Nobody needs to `fsync` a parent directory.

## Verification plan

The target theorem: the implementation refines the abstract model, operations are linearizable, and recovery after a crash (including a crash during recovery) reaches a state the model allows.

Planned tooling is Rust with Verus. The design tries to keep proofs in first-order Hoare logic with ownership and ghost state:

- Copy-on-write with an atomic root switch keeps the crash invariant short: the device encodes `dur`, and `dur` is well-formed.
- The checkpointer is a function from two immutable snapshots to a set of block writes, so it can be verified with sequential reasoning.
- Concurrency is confined to the in-memory layer.

Outside the proof:

- Timing ("durable within N ms") is a measured target only.
- Progress. The model allows any mutating operation to fail with ENOSPC, so it does not rule out an implementation that always fails.
- Media corruption detection rests on an assumed fault model for checksums.

## Open questions

- Total order or partial order for durable operations. A partial order (operations depend on each other when they touch a common inode) lets `fsync(file)` flush only what that file depends on, at the cost of a harder proof.
- Whether strict `fsync` needs an operation log on a fast device to get below the epoch commit time.
- Kernel module or FUSE. FUSE duplicates the in-memory tree in the kernel page cache.
- On-disk tree format, epoch sizing, memory reclaim, and backpressure for writers.
- A reserve so that unlink never fails with ENOSPC.
- Extensions: snapshots (a name for a past `dur`), multi-operation transactions, xattrs, quotas.

## Related work

- Verus: SMT-based verification for Rust.
- DaisyNFS (OSDI 2022): confines crash and concurrency reasoning to a transaction layer.
- PoWER and CapybaraKV (OSDI 2025): crash consistency through preconditions on storage writes.
- OptFS (SOSP 2013): separates ordering from durability.
- Rethink the Sync (OSDI 2006): durability matters only before output leaves the machine.

## Name

Firn is snow that has survived a melt season and is compacting into glacier ice. Fresh snow is memory, each layer is an epoch, and the ice below is the durable state, laid down in order.

## License

Not chosen yet.
