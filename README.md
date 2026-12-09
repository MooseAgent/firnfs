# firnfs

A formally verified, memory-first filesystem with ordered crash recovery.

## Status

An MVP. It mounts on Linux through FUSE, survives `kill -9`, and its core is machine-checked with [Verus](https://github.com/verus-lang/verus). It is not ready for data you care about: see [Limits](#limits).

## Guarantee

After a crash, the filesystem recovers to a state it actually passed through. Recent work may be lost. The surviving state is never a mix of old and new operations that did not exist at any one time.

Stated against the model: the durable state is always a prefix of the operation history, cut at a commit.

## What is proved

`cargo verus verify -p firn-core` checks these, with no `assume` or `admit` in the crate:

- Every operation keeps the tree well-formed: no dangling name, no node with two names (`model/laws.rs`).
- The in-memory tree does what the model prescribes for every operation: the same new tree on success, the same error and an unchanged tree on failure (`tree/fs.rs`).
- Decoding a log inverts encoding it (`wire/`).
- The directory map is a hash table proved against a plain map (`tree/names.rs`). Nothing about it is assumed.
- Commit is atomic under crashes. Every device write in `Store::commit_within` carries a proof that each state a crash could leave recovers to the old history or the new one (`store.rs`).
- Checkpoint is atomic under crashes and keeps the tree. Each state a crash could leave recovers to the old history or to a history whose replay is the current tree (`Store::checkpoint_within`).
- Recovery returns exactly the history the device holds, and the tree it builds is the replay of that history (`store.rs`).
- `lookup` and `read` return what the model says (`model/query.rs`, `tree/fs.rs`).

## What is trusted

- Verus, Z3, and rustc.
- The model in `model/`. It is the definition of correct, so it has to be read.
- The device model in `disk/mod.rs`: a 16-byte head write is atomic, an unsynced body write may leave any bytes in its range, and sync makes earlier writes durable. `disk/file.rs` implements it over a file with no proof.
- The specifications vstd assumes of the Rust standard library.
- All of `crates/firnfs`: the FUSE adapter, the lock, inode allocation, and the translation of nodes into attributes and directory listings.

## What is not proved

- Attributes and directory listings. The shell builds them from the verified tree with no proof.
- Linearizability. One mutex serializes everything, and the mutex is trusted.
- Progress and timing. The model lets any mutation fail with `ENOSPC`.
- Detection of media corruption. There are no checksums yet.
- The checkpoint planner (`tree/plan.rs`). It does not need a proof: the store replays its output and compares the result with the real tree, so a wrong plan fails the checkpoint and changes nothing.
- That the namespace has no cycles. It holds by construction, because a directory can only be renamed within its parent, but no theorem states it.

## Design

Memory is the primary copy. The device trails it.

- Every operation runs against an in-memory tree and returns without waiting for the device.
- Each successful operation is also appended, encoded, to a pending buffer.
- A commit appends the pending buffer to the log on the device, syncs, then moves a head that records the committed length, and syncs again. A crash before the head moves leaves the old history. A crash after leaves the new one.
- Recovery reads the head and replays the committed log.
- A checkpoint keeps the log short. The device body is two halves, and the head says which one holds the live log. A checkpoint writes a fresh log that rebuilds the current tree into the idle half, then switches the head. It runs at mount, when the log has doubled since the last checkpoint, and when the log is full.

So the on-disk format is a head and an operation log. The tree itself is not stored.

## Model

```
Meta  = { mode, uid, gid, mtime }
Entry = { dir: Ino, name }
Node  = { meta, link: Option<Entry>, body: File(bytes) | Dir(name -> Ino) }
Tree  = Ino -> Node
```

Well-formedness makes entries and links inverse: every entry names an existing node whose link is that entry, and every link is backed by its entry.

Operations: `Create`, `Unlink`, `Rename`, `Write`, `Truncate`, `SetMeta`, `Reap`. `Unlink` removes a name and leaves the node as an orphan. `Reap` removes an orphan. The shell reaps once the kernel drops its last reference, so an unlinked file stays usable while it is open.

The store keeps two histories, `durable` and `pending`. The tree is always `replay(durable + pending)`. `commit` moves `pending` to `durable`. `checkpoint` replaces both with one durable history that replays to the same tree. A crash drops `pending`.

## Layout

```
crates/firn-core    verified library
  model/            specification: state, operations, replay, laws
  tree/             in-memory tree, proved against the model
  wire/             byte formats and round-trip proofs
  disk/             device model (trusted) and file-backed device (trusted)
  store.rs          commit and recovery
crates/firnfs       unverified shell: CLI, lock, FUSE adapter
```

## Build and verify

Verification needs Verus `0.2026.12.06.d8ac11a`, which matches the pinned `vstd`. Put `verus` and `cargo-verus` on `PATH`, then:

```
cargo verus verify -p firn-core
cargo build --release
```

A plain `cargo build` erases all proof code.

## Use

```
firnfs mkfs disk.img 1G
firnfs mount disk.img /mnt/firn
fusermount3 -u /mnt/firn
```

`mount` runs in the foreground. It needs `fusermount3` on `PATH`.

Durability:

- Pending work is committed every 50 ms. `--commit-ms <n>` changes that.
- By default `fsync` commits before it returns.
- With `--relaxed`, `fsync` returns at once. A crash can lose up to one commit interval of acknowledged work. Ordering still holds. This is unsafe for programs that acknowledge something to another machine after `fsync`.

## Performance

`cargo run --release --example bench -- <scratch image path>` times the store on a file, without FUSE. One run on a 2-core cloud VM with a virtual disk:

| Workload | Result |
| --- | --- |
| Append 128 KiB blocks, commit every 8 MiB | 740 MiB/s |
| Create 100,000 empty files, one commit | 1.19 M files/s |
| One small operation, then commit | 10,068 commits/s |
| Checkpoint a 262 MiB tree | 0.98 s |
| Recover it (100,003 nodes) | 0.60 s |

Read these as an upper bound. A commit is two `fdatasync` calls, and on that VM they cost almost nothing. On hardware that really flushes, the commit rate will be the device's flush rate. Through FUSE, copying a 64 MiB file took 0.18 s on the same machine.

## Differences from POSIX

- No hard links.
- A directory cannot be renamed into a different parent. The call fails with `EXDEV`, which `mv` handles by copying.
- No atime, and ctime is reported as mtime.
- No device nodes, FIFOs, or sockets.
- No extended attributes or file locks.
- Permission checks are done by the kernel (`default_permissions`).

Stronger than typical Linux filesystems:

- Every operation is crash-atomic, including multi-block writes.
- Write-then-rename is crash-safe without `fsync`.
- Nobody needs to `fsync` a parent directory.

## Limits

- All file data lives in memory. The filesystem cannot hold more than fits in RAM.
- Usable space is half the image, because a checkpoint needs the other half.
- A checkpoint holds a second copy of the tree in memory while it runs, and operations wait for it.
- Mount replays the log, so mount time grows with the amount of data.
- Operations wait while a commit is in progress.
- Each file is one contiguous buffer, so growing a large file can copy it.
- After the first I/O error the store stops writing to the device, and later mutations fail with `EIO`.

## Roadmap

In priority order:

1. Keep file data on the device and only metadata in memory. This removes the RAM bound, the second copy during a checkpoint, and the replay of data at mount. It is the largest change and the one the rest of the design was planned around.
2. Commit without stalling operations, by handing the pending buffer to a committer. The invariant then has three histories: durable, in flight, and pending.
3. Checksums on the head and on log frames, so recovery detects corruption the device model does not cover.
4. Prove the assumed specifications in `tree/names.rs`, or drop them when vstd gains ordering laws for byte strings.
5. Prove the namespace acyclic, then allow renaming a directory into another parent.
6. Per-file `fsync`: a partial order on durable operations, so `fsync(file)` flushes only what that file depends on.
7. Extended attributes and hard links, if real workloads need them.

## Name

Firn is snow that has survived a melt season and is compacting into glacier ice. Fresh snow is memory, each layer is a commit, and the ice below is the durable state, laid down in order.

## License

MIT.
