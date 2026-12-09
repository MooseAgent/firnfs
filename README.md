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
- Commit is atomic under crashes, and operations may run while it flushes. A commit goes in two steps (`seal` and `settle` in `store/store.rs`), and the store is free between them. Every device write, by the commit or by an operation running beside it, carries a proof that each state a crash could leave recovers to the durable history, alone or with the whole batch in flight.
- Checkpoint is atomic under crashes and keeps the tree. Each state a crash could leave recovers to the old history or to a history whose replay is the current tree (`Store::checkpoint_within`).
- Recovery returns the history of the newest head the device bears out: the log has the digest the head names, and so does the data that head vouches for. Data a head does not vouch for was durable before the head was written. After any crash that is the durable history, alone or with the whole batch in flight. The tree recovery builds is the replay of that history.
- A write or a truncation at any offset does what `pwrite` and `ftruncate` do (`model/posix.rs`, `store/posix.rs`). The tree only replaces whole blocks, so the store widens a change to the block edges with the bytes already there, and the proof says the widened change is the asked one.
- `lookup` and `read` return what the model says, with `read` fetching the bytes from the device (`model/query.rs`, `tree/fs.rs`, `store/store.rs`).

## What is trusted

- Verus, Z3, and rustc.
- The model in `model/`. It is the definition of correct, so it has to be read.
- The device model in `disk/mod.rs`: an unflushed body write may leave any bytes in its range, and a flush makes durable everything written before it began. An unflushed write to a head slot leaves the old head, the new one, or bytes whose trailing digest does not match them. Bytes written while a flush runs are not covered by it. The store is told a flush finished by a token that only waiting on that flush produces. `disk/file.rs` implements the model over a file with no proof.
- BLAKE3, in two ways (`hash.rs`). The `blake3` crate computes it, with no proof. And the proof assumes that two different inputs never have the same digest. That is false as mathematics and is the standard cryptographic assumption: nobody can find such a pair.
- The specifications vstd assumes of the Rust standard library.
- All of `crates/firn-fuse`, which speaks the FUSE protocol to the kernel, and all of `crates/firnfs`: the FUSE adapter, the lock, inode allocation, and the translation of nodes into attributes and directory listings.

## What is not proved

- Attributes and directory listings. The shell builds them from the verified tree with no proof.
- Linearizability. One reader-writer lock orders everything: changes run alone, reads share. The lock and that split are trusted.
- Progress and timing. The model lets any mutation fail with `ENOSPC`.
- Detection of damage that is not a crash. The model has no bit rot. In practice the digests catch damage to a head, to the log, and to the hashed data of the newest commit. Damage to the newest commit looks like a crash that tore it, so recovery falls back to the commit before it. Damage to anything older in the log is reported. Data blocks of older commits are not checked.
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
- A commit appends the pending buffer to the log, writes a head, and flushes once. The head names the log's length, the BLAKE3 digest of the log, and the digest of the data the batch wrote. There are two head slots, and a commit writes the one that does not hold the newest head.
- A crash can leave the new head with only part of its batch. Recovery takes the newest head whose digests match the device and otherwise the other head, whose batch an earlier flush made durable. So one flush is enough: the digests tell a whole batch from a torn one. That is all a digest is used for. It makes nothing durable and it is not a defence against a failing medium.
- A digest costs time per byte, and the alternative, waiting for a flush before writing the head, costs time per commit. So a batch hashes at most 128 KiB of data, about what one core hashes during a device round trip. A write beyond that is not hashed. It rides the next flush, and the commit after that flush takes it with no digest, because its data is already durable. A large write followed by `fsync` therefore takes two flushes and no hashing, and a small one takes one flush and a short hash.
- The flush runs outside the store. Operations go on meanwhile and collect in the next batch. Their data lands only in free blocks, so it cannot disturb the batch being flushed.
- Recovery replays the log. It reads file data only for the newest batch, to check its digest.
- A checkpoint keeps the log short and frees blocks. The head says which log half is live. A checkpoint writes a fresh log that rebuilds the current tree into the idle half, flushes it, writes a head that names it, flushes again, and then treats every block the new log does not name as free. It runs at mount, when the log has doubled since the last checkpoint, and when the log or the data region is full.

The head also records the size of the device the filesystem was made for, since the layout follows from it, and a set of feature flags, none defined yet. A mount refuses a device of another size and a filesystem with a flag it does not know.

So the on-disk format is two head slots, an operation log, and data blocks. The tree itself is not stored.

The choices follow from current hardware. Memory is large enough to hold the metadata of a big tree, so lookups never touch the device. Flash has no seek cost, so data goes wherever a free run is, and never overwriting in place costs nothing. The expensive device calls are a flush and a round trip that has to wait for another, so a commit is one wave of writes and one flush, shared by many operations. See [Hardware assumed](#hardware-assumed).

## Hardware assumed

Three kinds of device, by what a durable write costs. The figures are from published measurements and vendor data, not ours, except the last row.

| Device | Write, one at a time | Flush | What limits a commit |
| --- | --- | --- | --- |
| Local NVMe with power-loss protection | about 10 µs | about free: an acknowledged write is durable | CPU per request |
| Local NVMe without it | about 10 µs | 0.5 to 3 ms | the number of flushes |
| Network volume | 40 µs to 2 ms | free or absent | round trips that wait for each other, and the number of requests |
| The VM used for the numbers below | 39 µs | none is sent | the same as a network volume |

Other figures the design leans on. A PCIe 5.0 drive takes 6 to 10 GB/s of sequential writes, which is more than one core hashes, so hashing has to spread over cores. A read costs several times a write on a local drive, so the write path should not read. Requests of 128 KiB and more make the per-request CPU cost vanish. Network volumes charge and throttle per request.

One rule serves all three kinds: a commit is one wave of writes that do not wait for each other, then at most one flush. The digests in the head are what allow that, since no write has to land before another. Where hashing would cost more than a second wave, the commit takes the second wave.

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

The store keeps three histories: `durable`, `flushing` and `pending`. The tree is always `replay(durable + flushing + pending)`. A commit moves `pending` to `flushing` when it writes the log and the head, and `flushing` to `durable` once the flush is done. `checkpoint` first finishes any batch in flight, then replaces everything with one durable history that replays to the same tree. A crash drops `pending`, and keeps `flushing` whole or not at all. A stored operation names an extent where the model operation has bytes, and it is resolved against the device before it is replayed.

## Layout

```
crates/firn-core    verified library
  model/            specification: state, operations, replay, laws
  tree/             in-memory tree and block maps, proved against the model
  stored.rs         operations as logged, and how they resolve to model operations
  wire/             byte formats and round-trip proofs
  hash.rs           BLAKE3 and the assumption made of it
  digest.rs         hash for the directory table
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

`mkfs` writes every byte of the image once, which took 7 seconds for 4 GiB here. A host filesystem is slow the first time a block of a file is written, and firnfs never overwrites in place, so without this every write pays that cost: appends with `fsync` ran at 4,300 to 4,700 per second on a sparse or reserved image and 5,900 to 6,300 on a written one, before later changes. `mkfs --sparse` skips the writing.

Requests travel over `/dev/fuse` by default. On Linux 6.14 or later the kernel can deliver them over io_uring, one queue per CPU, and firnfs then answers each request on the core its caller runs on. This is off in the kernel by default. To turn it on, as root, before mounting:

```
echo Y > /sys/module/fuse/parameters/enable_uring
```

If the kernel does not offer it, or a queue cannot be set up, firnfs stays on `/dev/fuse`.

Durability:

- Pending work is committed every 50 ms. `--commit-ms <n>` changes that.
- By default `fsync` commits before it returns.
- With `--relaxed`, `fsync` returns at once. A crash can lose up to one commit interval of acknowledged work. Ordering still holds. This is unsafe for programs that acknowledge something to another machine after `fsync`.

Tuning. Two options depend on what the device costs, and `firnfs probe disk.img` measures that and prints values for them. It writes a scratch file beside the image and removes it.

- `--commit-ms <n>`: time between timed commits.
- `--hash-budget <size>`: how much data a commit hashes to save a second flush. Raise it where a flush is slow, as on a drive without power-loss protection. Set it to 0 where a flush is free.

A cost gets an option only if it differs between devices by more than the code can find out or absorb. Everything else is fixed.

## Performance

All numbers are from one 2-core cloud VM with a virtual disk. Runs on it vary by up to a factor of two, so read them as rough.

The store alone, without FUSE (`cargo run --release --example bench -- <scratch image path>`), over several runs:

| Workload | Result |
| --- | --- |
| Append 128 KiB blocks, commit every 8 MiB | 1,290 to 1,390 MiB/s |
| Create 100,000 empty files, one commit | 1.12 to 1.17 M files/s |
| Write 4 KiB into each, one commit | 286,000 files/s |
| Unlink and reap 50,000, one commit | 817,000 to 958,000 files/s |
| One small operation, then commit | 17,100 to 21,800 commits/s |
| Checkpoint 50,000 files | 0.11 to 0.13 s |
| Recover them | 0.05 s |

Through the mount, against ext4 on the same disk, two runs for each transport:

| Workload | `/dev/fuse` | io_uring | ext4 |
| --- | --- | --- | --- |
| Write 1 GiB sequentially, then `fsync` | 930 to 1,030 MiB/s | 1,110 to 1,200 MiB/s | 1,670 to 1,965 MiB/s |
| Read it back from the page cache | 5,500 to 6,700 MiB/s | 5,300 to 5,600 MiB/s | 7,300 MiB/s |
| Overwrite random 4 KiB blocks | 21,000 to 22,000 /s | 40,000 to 47,000 /s | 48,000 /s |
| Create a 4 KiB file | 7,000 to 7,200 /s | 17,800 to 20,000 /s | 74,800 /s |
| Open and read a 4 KiB file | 370,000 to 404,000 /s | 309,000 to 465,000 /s | 375,000 /s |
| Append 512 bytes, then `fsync` | 6,100 to 8,300 /s | 7,300 to 10,000 /s | 12,500 to 15,000 /s |
| Unlink | 16,200 to 17,900 /s | 43,900 to 48,700 /s | 202,000 /s |
| `stat` of a missing name (one round trip) | 32,000 /s | 217,000 /s | 638,000 /s |

Cached reads match ext4, because the kernel serves them without calling the server. Everything that has to reach the server is slower: with io_uring, about 4 times for create and unlink, 2 times for sequential writes, and less for small overwrites and `fsync`. The ext4 column is ext4 directly on the disk, while firnfs writes into an image file on that ext4. On a loop-mounted image file ext4 itself wrote sequentially at 904 MiB/s and did 1,600 appends with `fsync` per second. The store is not the limit: it does an order of magnitude more operations per second than the mount delivers. The limit is the number of requests an operation takes and the cost of each.

Over `/dev/fuse` a round trip costs about 28 microseconds on this VM when the server wakes on another core, and about 3 on the same core. Over io_uring the server always answers on the caller's core. The cross-core cost is probably higher in a VM than on bare metal, so expect a smaller gain there.

Requests that only read share the lock. Two parallel cold reads of 768 MiB files ran at 920 to 970 MiB/s in total over io_uring, against 670 to 690 MiB/s when every request took the lock alone.

The kernel's writeback cache is off by default. With `--writeback-cache` the kernel batches small writes, and random 4 KiB overwrites rose to between 66,000 and 91,000 per second over io_uring. The kernel then also owns file times and sends them in requests of their own: create fell by about 20%, unlink by 35%, and append with `fsync` by 40%. firnfs already acknowledges a write without waiting for the device, so the second cache buys little elsewhere.

This VM's disk is a virtio device on a filesystem mounted `nobarrier`, so no flush reaches the device and `fdatasync` only waits for the writes. One direct 4 KiB write takes 39 microseconds here, a read 38, a 128 KiB write 60, and `fdatasync` after a direct write 1. So the commit numbers measure round trips, not flushes. On a drive without power-loss protection the commit rate is the flush rate.

A durable commit is one wave of writes and one flush. In one session the median `fsync` after a 512-byte append took 80 to 87 microseconds on firnfs and 71 to 72 on ext4; with two waves per commit it had been about 110 against 50. The write before it takes about 15 microseconds on firnfs and 2 on ext4, which is most of what is left of the gap in that row. BLAKE3 on one core here runs at about 1 GiB/s on inputs under 1 KiB, 4.6 on 4 KiB and 8 on 64 KiB and up. Hashing every written byte held sequential writes over io_uring to between 650 and 860 MiB/s; with the 128 KiB budget per batch they run at the figure in the table.

A sequential write costs about 1.2 seconds of CPU per GiB in copies, against 0.25 for a plain file, and the device takes the same gigabyte in 0.24 seconds. So the copies, not the device or the commit, are what is left.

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
- Operations wait while a checkpoint is in progress. They do not wait for a commit's flush, only for its two short steps.
- Changes run one at a time. Reads run in parallel with each other, not with a change.
- A checkpoint rewrites the whole metadata log, and mount replays it. Both grow with the number of files and extents, not with the amount of data.
- Space freed by an overwrite, a truncate or an unlink comes back at the next checkpoint. A full device triggers one.
- A write that does not cover whole blocks reads the edge blocks first.
- A write that fills the device part-way fails with `ENOSPC` and can leave its first part applied.
- Each log half is 1/64 of the device, at least 1 MiB. The metadata of the tree has to fit in one half.
- Damage to the newest commit, as opposed to a crash, is not reported: recovery returns the commit before it. File data is checked only where the newest head vouches for it.
- After the first I/O error the store stops writing to the device, and later mutations fail with `EIO`. A remount recovers the last commit.
- Through FUSE, metadata operations are several times slower than an in-kernel filesystem. See [Performance](#performance).
- Kernels that speak a FUSE protocol older than 7.36 are not supported.

## Roadmap

The aim is a filesystem you can put data you care about on. It is not there. Until it is, the on-disk format and every interface may change, and this is the time to change them: what is listed first is what is cheap to fix now and hard to fix later.

Before the format is fixed:

1. Stored metadata and incremental checkpoints. Today the tree has to fit in memory and in one log half, a mount replays the whole log, and a checkpoint rewrites all of it with operations waiting. This changes the format more than anything else here and needs a design first.
2. What a node is: hard links, extended attributes, change and access times. Each changes the model and the log records. Decide which are in before the format is fixed, and say which are out for good.
3. A second copy of the metadata, or a reasoned decision against one. Today one unreadable sector in the log or under both heads loses the filesystem.
4. Whether file data carries digests that are checked on read. They have to be per block and stored, at 32 bytes per 4 KiB.
5. Growing a filesystem. The head records the size the layout was made for and a mount refuses any other, so a resized image is refused, not misread. Growing needs a tool that rewrites the layout.

Before it holds data you care about:

1. A checker and a salvage tool that reads what it can from an image recovery refuses.
2. Tests from outside: the POSIX test suites that apply, random file operations checked against a plain file for days, and crash runs on a real device.
3. A smaller unproved shell. Attributes, directory listings, inode allocation and the lock are still trusted.
4. Clear behaviour at the edges: a full device, an I/O error, a device that drops flushes.

Performance, each following from [Hardware assumed](#hardware-assumed):

1. Data writes outside the lock. A write leases free blocks under the lock, fills them without it, and records the operation under it.
2. Direct, asynchronous device I/O on a raw block device: data in chunks of 128 KiB, the log padded to 4 KiB, and a commit submitted as one wave.
3. The commit record at the end of the log write, in place of a separate head write.
4. Allocation per core, placement hints that keep the log and data apart on the device, and discard of freed blocks.

## Name

Firn is snow that has survived a melt season and is compacting into glacier ice. Fresh snow is memory, each layer is a commit, and the ice below is the durable state, laid down in order.

## License

MIT.
