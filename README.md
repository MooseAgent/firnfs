# firnfs

A formally verified, memory-first filesystem with ordered crash recovery.

## Status

Early. It mounts on Linux through FUSE, keeps file data on the device, survives `kill -9`, and its core is machine-checked with [Verus](https://github.com/verus-lang/verus). It is not ready for data you care about: see [Limits](#limits).

## Guarantee

After a crash, the filesystem recovers to a state it actually passed through. Recent work may be lost. The surviving state is never a mix of old and new operations that did not exist at any one time.

Stated against the model: the durable state is always a prefix of the operation history, cut at a commit. A crash during a commit keeps all of its batch or none.

## What is proved

`cargo verus verify -p firn-core` checks these, with no `assume` or `admit` in the crate:

- Every operation keeps the tree well-formed: no dangling name, no node with two names (`model/laws.rs`).
- No operation closes a loop of parent links. A ranking exists in which every linked node sits one above its parent, and each operation keeps one (`model/acyclic.rs`). Removing the ancestor check from `rename` makes this proof fail.
- The in-memory tree does what the model prescribes for every operation: the same new tree on success, the same error and an unchanged tree on failure (`tree/fs.rs`). File contents are part of this: a file is a map from blocks to device extents, and its bytes are defined by reading those extents from the device (`tree/file.rs`).
- Decoding a log inverts encoding it (`wire/`).
- The directory map is a hash table proved against a plain map (`tree/names.rs`).
- A data write never changes the durable tree or the current one. It only touches blocks the allocator had free, and no file refers to a free block (`store/marks.rs`, `store/image.rs`).
- Commit is atomic under crashes, and operations may run while it flushes. A commit goes in steps (`seal`, `publish`, `settle` in `store/store.rs`), and the store is free between them. Every device write, by the commit or by an operation running beside it, carries a proof that each state a crash could leave recovers to the durable history, alone or with the whole batch in flight.
- Checkpoint is atomic under crashes and keeps the tree. Each state a crash could leave recovers to the old history or to a history whose replay is the current tree (`Store::checkpoint_within`).
- Recovery returns exactly the history the device holds, and only if the head and the log match their checksums. The tree it builds is the replay of that history.
- `lookup` and `read` return what the model says, with `read` fetching the bytes from the device (`model/query.rs`, `tree/fs.rs`, `store/store.rs`).

## What is trusted

- Verus, Z3, and rustc.
- The model in `model/`. It is the definition of correct, so it has to be read.
- The device model in `disk/mod.rs`: a 40-byte head write is atomic, an unsynced body write may leave any bytes in its range, and a flush makes durable everything written before it began. Bytes written while a flush runs are not covered by it. The store is told a flush finished by a token that only waiting on that flush produces. `disk/file.rs` implements the model over a file with no proof.
- The specifications vstd assumes of the Rust standard library.
- All of `crates/firn-fuse`, which speaks the FUSE protocol to the kernel, and all of `crates/firnfs`: the FUSE adapter, the lock, inode allocation, the translation of nodes into attributes and directory listings, and the widening of a write to block edges.

## What is not proved

- Attributes and directory listings. The shell builds them from the verified tree with no proof.
- Unaligned writes. The model accepts only block-aligned writes. The shell reads the edge blocks and writes whole blocks, and that step has no proof. The end-to-end test compares it with Linux.
- Linearizability. One reader-writer lock orders everything: changes run alone, reads share. The lock and that split are trusted.
- Progress and timing. The model lets any mutation fail with `ENOSPC`.
- Detection of damaged file data. The head and the log are checksummed. Data blocks are not.
- That the checksum catches every fault. It is 64-bit FNV-1a: any single changed byte is caught, larger damage with high probability, and a deliberate forgery is not.
- The checkpoint planner (`tree/plan.rs`). It does not need a proof: the store replays its output and compares the result with the real tree, so a wrong plan fails the checkpoint and changes nothing.

## Design

Memory holds the namespace and the block maps. The device holds the file data and an operation log. Memory is the primary copy of the metadata, and the device trails it.

The device body has three regions:

```
log half 0 | log half 1 | data blocks (4096 bytes each)
```

- A write first puts its bytes into free blocks, then updates the in-memory block map and queues a small record that names the extent. The record carries no data.
- Nothing is overwritten in place. Overwriting a block allocates a new one. Blocks are freed only at a checkpoint, so every block the durable history refers to stays intact until the head has moved past that history.
- Each successful operation is appended, encoded, to a pending buffer.
- A commit appends the pending buffer to the log and flushes, which also makes the data durable. Then it moves a head that records the committed length and its checksum, and flushes again. A crash before the head moves leaves the old history. A crash after leaves the new one.
- Both flushes run outside the store. Operations go on meanwhile and collect in the next batch. Their data lands only in free blocks, so it cannot disturb the batch being flushed.
- Recovery reads the head, checks the checksums, and replays the committed log. It reads no file data.
- A checkpoint keeps the log short and frees blocks. The head says which log half is live. A checkpoint writes a fresh log that rebuilds the current tree into the idle half, switches the head, and then treats every block the new log does not name as free. It runs at mount, when the log has doubled since the last checkpoint, and when the log or the data region is full.

So the on-disk format is a head, an operation log, and data blocks. The tree itself is not stored.

The choices follow from current hardware. Memory is large enough to hold the metadata of a big tree, so lookups never touch the device. Flash has no seek cost, so data goes wherever a free run is, and never overwriting in place costs nothing. A flush is the expensive device call, so many operations share one.

## Model

```
Meta  = { mode, uid, gid, mtime }
Entry = { dir: Ino, name }
Node  = { meta, link: Option<Entry>, body: File(bytes) | Dir(name -> Ino) }
Tree  = Ino -> Node
```

Well-formedness makes entries and links inverse: every entry names an existing node whose link is that entry, and every link is backed by its entry.

Operations: `Create`, `Unlink`, `Rename`, `Write`, `Truncate`, `SetMeta`, `Reap`. `Unlink` removes a name and leaves the node as an orphan. `Reap` removes an orphan. The shell reaps once the kernel drops its last reference, so an unlinked file stays usable while it is open.

`Write` starts on a block edge and ends on one or at the end of the file. `Truncate` shrinks only to a block edge. These rules are in the model so that a stored file is always a list of whole blocks.

`Rename` refuses to move a directory into itself or anything below it.

The store keeps three histories: `durable`, `flushing` and `pending`. The tree is always `replay(durable + flushing + pending)`. A commit moves `pending` to `flushing` when it writes the log, and `flushing` to `durable` once the new head is on stable storage. `checkpoint` first finishes any batch in flight, then replaces everything with one durable history that replays to the same tree. A crash drops `pending`, and keeps `flushing` whole or not at all. A stored operation names an extent where the model operation has bytes, and it is resolved against the device before it is replayed.

## Layout

```
crates/firn-core    verified library
  model/            specification: state, operations, replay, laws
  tree/             in-memory tree and block maps, proved against the model
  stored.rs         operations as logged, and how they resolve to model operations
  wire/             byte formats and round-trip proofs
  digest.rs         checksum
  disk/             device model (trusted) and file-backed device (trusted)
  store/            layout, block allocator, commit, checkpoint, recovery
crates/firn-fuse    unverified transport: the FUSE protocol over /dev/fuse and io_uring
crates/firnfs       unverified shell: CLI, lock, request handlers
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

`mkfs` writes every byte of the image once, which took 7 seconds for 4 GiB here. A host filesystem is slow the first time a block of a file is written, and firnfs never overwrites in place, so without this every write pays that cost: appends with `fsync` ran at 4,300 to 4,700 per second on a sparse or reserved image and 5,900 to 6,300 on a written one, before a later change took that to 7,400 to 7,700. `mkfs --sparse` skips the writing.

Requests travel over `/dev/fuse` by default. On Linux 6.14 or later the kernel can deliver them over io_uring, one queue per CPU, and firnfs then answers each request on the core its caller runs on. This is off in the kernel by default. To turn it on, as root, before mounting:

```
echo Y > /sys/module/fuse/parameters/enable_uring
```

If the kernel does not offer it, or a queue cannot be set up, firnfs stays on `/dev/fuse`.

Durability:

- Pending work is committed every 50 ms. `--commit-ms <n>` changes that.
- By default `fsync` commits before it returns.
- With `--relaxed`, `fsync` returns at once. A crash can lose up to one commit interval of acknowledged work. Ordering still holds. This is unsafe for programs that acknowledge something to another machine after `fsync`.

## Performance

All numbers are from one 2-core cloud VM with a virtual disk. Runs on it vary by up to a factor of two, so read them as rough.

The store alone, without FUSE (`cargo run --release --example bench -- <scratch image path>`), over several runs:

| Workload | Result |
| --- | --- |
| Append 128 KiB blocks, commit every 8 MiB | 590 to 1,020 MiB/s |
| Create 100,000 empty files, one commit | 0.54 to 1.06 M files/s |
| Write 4 KiB into each, one commit | 100,000 to 217,000 files/s |
| Unlink and reap 50,000, one commit | 310,000 to 900,000 files/s |
| One small operation, then commit | 7,400 to 13,700 commits/s |
| Checkpoint 50,000 files | 0.12 to 0.31 s |
| Recover them | 0.05 to 0.07 s |

Through the mount, against ext4 on the same disk, two runs for each transport:

| Workload | `/dev/fuse` | io_uring | ext4 |
| --- | --- | --- | --- |
| Write 1 GiB sequentially, then `fsync` | 350 to 690 MiB/s | 810 to 930 MiB/s | 1,965 MiB/s |
| Read it back from the page cache | 5,500 to 6,700 MiB/s | 5,300 to 5,600 MiB/s | 7,300 MiB/s |
| Overwrite random 4 KiB blocks | 21,000 to 22,000 /s | 40,000 to 47,000 /s | 48,000 /s |
| Create a 4 KiB file | 7,000 to 7,200 /s | 17,800 to 20,000 /s | 74,800 /s |
| Open and read a 4 KiB file | 370,000 to 404,000 /s | 309,000 to 465,000 /s | 375,000 /s |
| Append 512 bytes, then `fsync` | 5,600 to 5,700 /s | 7,400 to 7,700 /s | 9,100 /s |
| Unlink | 16,200 to 17,900 /s | 43,900 to 48,700 /s | 202,000 /s |
| `stat` of a missing name (one round trip) | 32,000 /s | 217,000 /s | 638,000 /s |

Cached reads match ext4, because the kernel serves them without calling the server. Everything that has to reach the server is slower: with io_uring, about 4 times for create and unlink, 2 times for sequential writes, and less for small overwrites and `fsync`. The ext4 column is ext4 directly on the disk, while firnfs writes into an image file on that ext4. On a loop-mounted image file ext4 itself wrote sequentially at 904 MiB/s and did 1,600 appends with `fsync` per second. The store is not the limit: it does an order of magnitude more operations per second than the mount delivers. The limit is the number of requests an operation takes and the cost of each.

Over `/dev/fuse` a round trip costs about 28 microseconds on this VM when the server wakes on another core, and about 3 on the same core. Over io_uring the server always answers on the caller's core. The cross-core cost is probably higher in a VM than on bare metal, so expect a smaller gain there.

Requests that only read share the lock. Two parallel cold reads of 768 MiB files ran at 920 to 970 MiB/s in total over io_uring, against 670 to 690 MiB/s when every request took the lock alone.

The kernel's writeback cache is off by default. With `--writeback-cache` the kernel batches small writes, and random 4 KiB overwrites rose to between 66,000 and 91,000 per second over io_uring. The kernel then also owns file times and sends them in requests of their own: create fell by about 20%, unlink by 35%, and append with `fsync` by 40%. firnfs already acknowledges a write without waiting for the device, so the second cache buys little elsewhere.

The commit numbers flatter the design on this VM, where `fdatasync` costs about 0.1 ms. On a device that really flushes, the commit rate is the flush rate.

A durable commit is two flushes in order: the log and data first, then the head. On this VM that pattern costs 90 to 110 microseconds at the device, and `fsync` on firnfs takes about 110. ext4 commits with about one flush. Going to one would mean trusting a checksum to reject a torn log, which the proof does not do today.

A sequential write now costs about 1.2 seconds of CPU per GiB in copies, against 0.25 for a plain file, and the device takes the same gigabyte in 0.24 seconds. So the copies, not the device or the commit, are what is left.

This is not yet competitive with a mature in-kernel filesystem for metadata-heavy or write-heavy work. Closing the gap further needs fewer requests per operation, direct I/O to the device so data is not copied through the page cache twice, and an engine that does not serialize every request behind one lock.

## Differences from POSIX

- No hard links.
- No atime, and ctime is reported as mtime.
- No device nodes, FIFOs, or sockets.
- No extended attributes or file locks.
- Permission checks are done by the kernel (`default_permissions`).
- `fsync` on any file commits every pending operation, in order. There is one history, so one file cannot become durable ahead of an earlier operation on another.

Stronger than typical Linux filesystems:

- Every operation is crash-atomic, including multi-block writes.
- Write-then-rename is crash-safe without `fsync`.
- Nobody needs to `fsync` a parent directory.

## Limits

- Metadata lives in memory: the tree, one extent per run of file blocks, and one byte per device block for the allocator (256 MiB per TiB).
- Operations wait while a checkpoint is in progress. They no longer wait for a commit's flushes, only for its three short steps.
- Changes run one at a time. Reads run in parallel with each other, not with a change.
- A checkpoint rewrites the whole metadata log, and mount replays it. Both grow with the number of files and extents, not with the amount of data.
- Space freed by an overwrite, a truncate or an unlink comes back at the next checkpoint. A full device triggers one.
- A write that does not cover whole blocks reads the edge blocks first.
- A write that fills the device part-way fails with `ENOSPC` and can leave its first part applied.
- Each log half is 1/64 of the device, at least 1 MiB. The metadata of the tree has to fit in one half.
- File data is not checksummed.
- After the first I/O error the store stops writing to the device, and later mutations fail with `EIO`. A remount recovers the last commit.
- Through FUSE, metadata operations are several times slower than an in-kernel filesystem. See [Performance](#performance).
- Kernels that speak a FUSE protocol older than 7.36 are not supported.

## Roadmap

In priority order:

1. One flush per commit in place of two. The head already carries the log's checksum, so a second head slot lets recovery pick the newest head whose log matches.
2. Fewer copies per written byte. Today there are three: into the kernel's cache, into the server, and into the image's cache. Direct I/O to the device removes the last one. A write also still holds the lock while its data is copied.
3. Direct I/O for data blocks, then the kernel's extent-mapped I/O for FUSE once it is merged, so file data stops passing through the server.
4. Incremental checkpoints, so the cost follows what changed and not the size of the tree.
5. Prove the shell's widening of unaligned writes, or move it into the store.
6. Checksums on data blocks, kept in the write record.
7. A bitmap allocator with per-group summaries in place of one byte per block.
8. Extended attributes and hard links, if real workloads need them.

## Name

Firn is snow that has survived a melt season and is compacting into glacier ice. Fresh snow is memory, each layer is a commit, and the ice below is the durable state, laid down in order.

## License

MIT.
