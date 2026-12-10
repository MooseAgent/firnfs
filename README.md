# firnfs

A formally verified, memory-first filesystem with ordered crash recovery and volumes that fork in constant time.

## Status

Early. It mounts on Linux through FUSE, keeps file data on the device, survives `kill -9`, and its core is machine-checked with [Verus](https://github.com/verus-lang/verus). A device holds many volumes. A volume can be sealed and then forked, and a fork shares everything with its parent until it writes. That is what a container runtime needs from storage, and a containerd snapshotter is included. It is not ready for data you care about: see [Limits](#limits).

## Guarantee

After a crash, the filesystem recovers to a state it actually passed through. Recent work may be lost. The surviving state is never a mix of old and new operations that did not exist at any one time. This holds across volumes: all of them recover to the same moment.

Stated against the model: the durable state is always a prefix of the operation history, cut at a commit. A crash during a commit keeps all of its batch or none.

A sealed volume never changes. A file that a fork inherited and has not changed is, byte for byte, the file its owner has.

## What is proved

`cargo verus verify -p firn-core` checks these, with no `assume` or `admit` in the crate:

- Every edit keeps a tree well-formed: no dangling name, no stale link, and at most one name for a directory (`model/laws.rs`).
- Every set of volumes a history can build is sound (`model/lineage.rs`): each tree is well-formed, each volume but the first was forked from a sealed one, and a sealed volume stays as it is for as long as it exists.
- Each node records its owner, the volume that last changed it, and a fork inherits nodes with their owners. Proved: a node equals the node its owner has at that inode, and an owner other than the volume itself is sealed (`owner_has_it`). So two volumes that hold a file with the same owner hold the same file, and nothing can change it. The mount relies on this to let forks share cached pages.
- A fork copies no node. The nodes of a tree are a persistent 64-way trie, proved against a plain map (`tree/nodes.rs`); a fork shares the whole trie and a change copies one path. A file's block map is a vector in chunks behind shared pointers, proved against a plain sequence (`tree/blocks.rs`): a copy shares every chunk and a change copies one.
- No edit closes a loop of parent links. A ranking exists in which every linked directory sits one above its parent, and each edit keeps one (`model/acyclic.rs`). Removing the ancestor check from `rename` makes this proof fail.
- The in-memory volumes do what the model prescribes for every operation: the same new state on success, the same error and an unchanged state on failure (`tree/fs.rs`, `tree/volumes.rs`). File contents are part of this: a file is a map from blocks to device extents, and its bytes are defined by reading those extents from the device (`tree/file.rs`).
- Decoding a log inverts encoding it (`wire/`).
- The directory map is a hash table proved against a plain map (`tree/names.rs`).
- A data write never changes the durable volumes or the current ones. It only touches blocks the allocator had free, and no file refers to a free block (`store/marks.rs`, `store/image.rs`).
- Commit is atomic under crashes, and operations may run while it flushes. A commit goes in two steps (`seal` and `settle` in `store/store.rs`), and the store is free between them. Every device write, by the commit or by an operation running beside it, carries a proof that each state a crash could leave recovers to the durable history, alone or with the whole batch in flight.
- Checkpoint is atomic under crashes and keeps every volume. Each state a crash could leave recovers to the old history or to a history whose replay is the current state (`Store::checkpoint_within`). The check that the new history rebuilds the current state compares a fork with its parent and skips what the two share, so it takes time in what volumes changed (`levels_alike_since`).
- Recovery returns the history of the newest head the device bears out: the log has the digest the head names, and so does the data that head vouches for. Data a head does not vouch for was durable before the head was written. After any crash that is the durable history, alone or with the whole batch in flight. The volumes recovery builds are the replay of that history.
- A write or a truncation at any offset does what `pwrite` and `ftruncate` do (`model/posix.rs`, `store/posix.rs`). The tree only replaces whole blocks, so the store widens a change to the block edges with the bytes already there, and the proof says the widened change is the asked one.
- `lookup` and `read` return what the model says, with `read` fetching the bytes from the device (`model/query.rs`, `tree/fs.rs`, `store/store.rs`).

## What is trusted

- Verus, Z3, and rustc.
- The model in `model/`. It is the definition of correct, so it has to be read.
- The device model in `disk/mod.rs`: an unflushed body write may leave any bytes in its range, and a flush makes durable everything written before it began. An unflushed write to a head slot leaves the old head, the new one, or bytes whose trailing digest does not match them. Bytes written while a flush runs are not covered by it. The store is told a flush finished by a token that only waiting on that flush produces. `disk/file.rs` implements the model over a file with no proof.
- BLAKE3, in two ways (`hash.rs`). The `blake3` crate computes it, with no proof. And the proof assumes that two different inputs never have the same digest. That is false as mathematics and is the standard cryptographic assumption: nobody can find such a pair.
- The specifications vstd assumes of the Rust standard library, and three of our own for `Arc` (`tree/arc.rs`): a value reached through a shared pointer is the value put there, whether it is borrowed in place, copied out, or found to be the same allocation.
- All of `crates/firn-fuse`, which speaks the FUSE protocol to the kernel, and all of `crates/firnfs`: the FUSE adapter, the lock, the names it gives new inodes and volumes, the table of what the kernel's ids stand for, and the translation of nodes into attributes and directory listings.
- The kernel's retry after `ESTALE`, which the first write through a fork depends on (see [Sharing between forks](#sharing-between-forks)).
- `snapshotter/`, the containerd snapshotter. It is a thin Go program with no proof.

## What is not proved

- Attributes and directory listings. The shell builds them from the verified tree with no proof.
- Linearizability. One reader-writer lock orders everything: changes run alone, reads share. The lock and that split are trusted.
- Progress and timing. The model lets any mutation fail with `ENOSPC`.
- Detection of damage that is not a crash. The model has no bit rot. In practice the digests catch damage to a head, to the log, and to the hashed data of the newest commit. Damage to the newest commit looks like a crash that tore it, so recovery falls back to the commit before it. Damage to anything older in the log is reported. Data blocks of older commits are not checked.
- The checkpoint planner (`tree/plan.rs`). It does not need a proof: the store replays its output and compares the result with the real volumes, so a wrong plan fails the checkpoint and changes nothing.
- That a write, a truncate or a new owner takes a file's capabilities and set-id bits. The kernel leaves that to the server (`FUSE_HANDLE_KILLPRIV_V2`) and the shell does it with no proof.
- That the mount shares a file between forks only when the core says it may. The theorem is proved; the code that keys the kernel's inodes by owner is in the shell.

## Design

Memory holds the namespaces and the block maps. The device holds the file data and an operation log. Memory is the primary copy of the metadata, and the device trails it.

A device holds volumes. A volume is a tree with its own inode numbers. `Fork` makes a new volume that starts as a sealed one, `Seal` makes a volume read-only for good, and `Drop` removes a volume once its forks are gone. Volume 0 is sealed and empty, so forking it makes an empty volume. Volumes share one log, one allocator and one history.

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
- A checkpoint keeps the log short and frees blocks. The head says which log half is live. A checkpoint writes a fresh log that rebuilds the current volumes into the idle half, each as a fork of its parent followed by what sets it apart, flushes it, writes a head that names it, flushes again, and then treats every block the new log does not name as free. It runs at mount, when the log has doubled since the last checkpoint, and when the log or the data region is full.

The head also records the size of the device the filesystem was made for, since the layout follows from it, and a set of feature flags, none defined yet. A mount refuses a device of another size and a filesystem with a flag it does not know.

So the on-disk format is two head slots, an operation log, and data blocks. The trees themselves are not stored.

The choices follow from current hardware. Memory is large enough to hold the metadata of a big tree, so lookups never touch the device. Flash has no seek cost, so data goes wherever a free run is, and never overwriting in place costs nothing. The expensive device calls are a flush and a round trip that has to wait for another, so a commit is one wave of writes and one flush, shared by many operations. See [Hardware assumed](#hardware-assumed).

## Sharing between forks

A container host runs many forks of a few sealed volumes. Three things should cost what the forks changed and nothing more: time to fork, memory, and the kernel's page cache.

Time and memory follow from the trie. A fork takes a reference to its parent's root. A change copies the path to one node, at most eleven levels of 64 pointers, and the node. A file's node holds its block map in chunks of 512 blocks, shared the same way, so a write copies one chunk. File blocks are never copied: a fork's file names the same extents until a write replaces some of them with new blocks. Measured here: 1,000 forks of a volume with 30,000 files took 75 microseconds each, most of it the commit, and added no measurable memory. A mount with those 1,000 forks present is ready in 0.14 seconds.

The page cache is the hard one. The kernel caches pages per inode, so forks share pages only if they share inodes, and a FUSE request names an inode, not the path that led to it. firnfs gives a directory the id (volume, inode) and anything else the id (owner, inode). A file no fork has changed then has one id in every fork and its pages are cached once. `mincore` in the tests shows a page read through one fork resident when the file is opened through another.

The first change through a fork has to give that fork its own file, and the request for it names only the shared inode. firnfs answers `ESTALE`. The kernel then looks the name up again and retries, which is how it treats a file handle that has gone stale on a network filesystem. That lookup names the directory, so it names the fork, and firnfs makes the file the fork's own before it answers: one logged operation that copies no data. The retry lands on the new inode. The lookup and the refused request come from the same thread, which is how they are matched.

What this costs:

- The server has to answer `open`, which it otherwise leaves to the kernel. That is one more round trip per open and one for the close. `--unshared` turns sharing off and gets them back. See [Performance](#performance).
- A descriptor opened before a file's first change in its fork keeps reading the shared file. A file's first change behaves like a replacement by rename, with the inode number kept. overlayfs has the same property for memory maps, and had it for reads until Linux 4.19. Every later open sees the fork's file, and so does every other name of it: the kernel is told to drop them.
- A change through a descriptor that was opened read-only, such as `fchmod`, fails with `ESTALE` on a file its fork has not changed. The kernel retries by path only. The same goes for a path through `/proc/self/fd` to a descriptor opened with `O_PATH`, which is how systemd changes modes and owners. Changes to directories and to files the fork has already changed are not affected.
- Two forks that lock an inherited file through read-only descriptors lock one kernel inode, and so each other. A lock taken through a descriptor opened for writing is the fork's own.
- The server must run in a PID namespace that can see the callers, or it cannot match the two requests and the first write to a shared file fails.

Other designs were considered. FUSE passthrough to a backing file shares the backing file's cache, but the kernel ties an inode to one backing file while it is open, so a writer cannot switch it under a reader. Extent maps for passthrough (FUSE 7.47) would share at block granularity with per-fork inodes, which is the right answer, but they target DAX devices only so far.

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
Meta   = { mode, rdev, uid, gid, mtime, ctime }
Entry  = { dir: Ino, name }
Node   = { meta, links: Set<Entry>, body: File(bytes) | Dir(name -> Ino), xattrs: name -> bytes, owner: Vol }
Tree   = Ino -> Node
Volume = { tree, sealed, parent: Vol }
Space  = Vol -> Volume
```

Well-formedness makes entries and links inverse: every entry names an existing node that lists the entry among its links, and every link is backed by its entry. A file may have many names. A directory has one at most.

Edits change one tree: `Create`, `Unlink`, `Rename`, `Link`, `Write`, `Truncate`, `SetMeta`, `SetXattr`, `Reap`. `Unlink` removes a name. A node left with none is an orphan, and `Reap` removes it. The shell reaps once the kernel drops its last reference, so an unlinked file stays usable while it is open. Every node an edit touches becomes the editing volume's.

Every edit carries its time. A node's `ctime` is the time of the last edit that touched it. Its `mtime` is the time its content last changed: a file's bytes, or a directory's names. There is no access time.

Operations change the space: an edit in a volume that is not sealed, `Fork`, `Seal`, `Drop`. A fork's number has to be above its parent's, so every line of descent runs down to volume 0. `Drop` refuses a volume that still has forks, so an inherited node always has its owner to be read from.

`Write` starts on a block edge and ends on one or at the end of the file. `Truncate` shrinks only to a block edge. These rules are in the model so that a stored file is always a list of whole blocks.

`Rename` refuses to move a directory into itself or anything below it, and leaves two names of one file alone.

The store keeps three histories: `durable`, `flushing` and `pending`. The state is always `replay(durable + flushing + pending)`. A commit moves `pending` to `flushing` when it writes the log and the head, and `flushing` to `durable` once the flush is done. `checkpoint` first finishes any batch in flight, then replaces everything with one durable history that replays to the same state. A crash drops `pending`, and keeps `flushing` whole or not at all. A stored operation names an extent where the model operation has bytes, and it is resolved against the device before it is replayed.

## Layout

```
crates/firn-core    verified library
  model/            specification: trees, edits, volumes, replay, laws
  tree/             in-memory trees, the node trie, volumes, proved against the model
  stored.rs         operations as logged, and how they resolve to model operations
  wire/             byte formats and round-trip proofs
  hash.rs           BLAKE3 and the assumption made of it
  digest.rs         hash for the directory table
  disk/             device model (trusted) and file-backed device (trusted)
  store/            layout, block allocator, commit, checkpoint, recovery
crates/firn-fuse    unverified transport: the FUSE protocol over /dev/fuse and io_uring
crates/firnfs       unverified shell: CLI, lock, kernel ids, request handlers
snapshotter         unverified containerd snapshotter, in Go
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
ls /mnt/firn            # 0  1
fusermount3 -u /mnt/firn
```

`mount` runs in the foreground. It needs `fusermount3` on `PATH`. The mount point is the directory of volumes, each named by its number. `mkfs` makes volume 1, empty and owned by whoever ran it, so `/mnt/firn/1` is where files go on a filesystem that is never forked.

```
firnfs seal /mnt/firn 1          # volume 1 is read-only from here on
firnfs fork /mnt/firn 1          # prints the new volume's number, say 2
firnfs fork /mnt/firn 0          # a new empty volume
firnfs drop /mnt/firn 2
```

These are ioctls on the mount point, open to whoever mounted the filesystem and to root, and durable when they return. A rename from one volume to another fails with `EXDEV`.

Mounted by root, the filesystem serves other users and allows setuid files, as a container's root needs. Mounted by anyone else it is `nosuid,nodev` and private to that user.

With containerd. Run the snapshotter beside a mounted filesystem and name it in containerd's configuration:

```
go build -o firnfs-snapshotter ./snapshotter
firnfs-snapshotter -mount /mnt/firn -root /var/lib/firnfs-snapshotter -address /run/firnfs-snapshotter.sock

# /etc/containerd/config.toml
[proxy_plugins.firnfs]
  type = "snapshot"
  address = "/run/firnfs-snapshotter.sock"

ctr run --snapshotter firnfs docker.io/library/alpine:latest demo sh
```

Prepare is a fork, Commit is a seal, Remove is a drop, and a snapshot reaches the runtime as a bind mount of its volume's directory. A container's root is then one filesystem with nothing stacked on it, and every container is served from one mount. containerd's snapshotter suite passes. Here containerd 2.4.2 imported and unpacked an Alpine image through it and the result matched a plain extraction. Running a container on it has not been tried here.

`mkfs` writes every byte of the image once, which took 7 seconds for 4 GiB here. A host filesystem is slow the first time a block of a file is written, and firnfs never overwrites in place, so without this every write pays that cost: appends with `fsync` ran at 4,300 to 4,700 per second on a sparse or reserved image and 5,900 to 6,300 on a written one, before later changes. `mkfs --sparse` skips the writing.

Requests travel over `/dev/fuse` by default. On Linux 6.14 or later the kernel can deliver them over io_uring, one queue per CPU, and firnfs then answers each request on the core its caller runs on. This is off in the kernel by default. To turn it on, as root, before mounting:

```
echo Y > /sys/module/fuse/parameters/enable_uring
```

If the kernel does not offer it, or a queue cannot be set up, firnfs stays on `/dev/fuse`.

`--unshared` gives every fork its own inodes. Forks then cache the same file once each, and opening a file costs no round trip. Use it for a filesystem that is not forked.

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
| Append 128 KiB blocks, commit every 8 MiB | 580 to 2,300 MiB/s |
| Create 100,000 empty files, one commit | 0.82 to 1.28 M files/s |
| Write 4 KiB into each, one commit | 190,000 to 318,000 files/s |
| Unlink and reap 50,000, one commit | 0.51 to 1.26 M files/s |
| One small operation, then commit | 13,200 to 17,900 commits/s |
| Checkpoint 50,000 files | 0.09 to 0.13 s |
| Recover them | 0.04 to 0.06 s |

The append row had two modes on the day it was measured, near 600 and near 2,000, with the same binary.

Volumes:

| Measure | Result |
| --- | --- |
| Fork a sealed volume of 30,000 files, durable | 75 µs |
| Memory for 1,000 such forks | below what `VmRSS` shows in MiB |
| First write to an inherited file through a fork, with open and close | 130 µs |
| Mount with those 1,000 forks, 200 of them changed | 0.14 s |

Before the checkpoint check learned to skip what a fork shares with its parent, that mount took 2.4 seconds.

One large file. A 4 GiB file in a sealed volume, 200 forks, and one 4 KiB write at a random place in each fork's file:

| Measure | Block map copied whole | Block map in shared chunks |
| --- | --- | --- |
| First write in a fork, with open and close, median | 8,200 µs | 320 µs |
| Worst of the 200 | 13,100 µs | 850 µs |
| Server memory after the 200 writes | 3,300 MiB | 28 MiB |
| Mount afterwards | not finished after 10 minutes | 0.11 s |

The left column is the code as it was a few commits earlier. Its checkpoint also restated each fork's file whole, so the mount rebuilt 200 full block maps. A checkpoint now restates the blocks that changed, and its check passes over the chunks a fork's file shares with its parent's.

Through the mount over io_uring, against ext4 on the same disk, two or more runs each:

| Workload | Shared (default) | `--unshared` | ext4 |
| --- | --- | --- | --- |
| Write 1 GiB sequentially, then `fsync` | 910 to 1,510 MiB/s | 1,220 to 1,330 MiB/s | 1,060 to 2,070 MiB/s |
| Read it back from the page cache | 5,000 to 6,700 MiB/s | 5,500 to 6,600 MiB/s | 5,900 to 8,400 MiB/s |
| Overwrite random 4 KiB blocks | 28,600 to 51,700 /s | 44,400 to 47,200 /s | 33,600 to 53,600 /s |
| Create a 4 KiB file | 12,600 to 13,900 /s | 11,000 to 12,300 /s | 96,000 to 107,000 /s |
| Open and read a 4 KiB file | 113,000 to 132,000 /s | 408,000 to 425,000 /s | 382,000 to 450,000 /s |
| Append 512 bytes, then `fsync` | 8,700 to 9,300 /s | 7,600 to 8,100 /s | 5,500 to 11,700 /s |
| Unlink | 10,800 to 28,600 /s | 24,400 to 28,900 /s | 180,000 to 235,000 /s |
| `stat` of a missing name, first time (one round trip) | 218,000 to 230,000 /s | 210,000 to 225,000 /s | 539,000 to 733,000 /s |

The one row where the two modes differ beyond the noise is open and read: sharing costs a round trip for the open and one for the close, about 3 times on that workload. Reads themselves never reach the server in either mode once the pages are cached. The first write to a file after its attributes were fetched costs one more round trip than it did before extended attributes: the kernel asks whether the file has capabilities to drop, and remembers the answer. A second `stat` of a missing name does not reach the server either: the kernel caches the miss.

Create and unlink are several times slower than ext4. Sequential writes, small overwrites and `fsync` were within the noise of ext4 on this VM or somewhat below it. The ext4 column is ext4 directly on the disk, while firnfs writes into an image file on that ext4. On a loop-mounted image file ext4 itself wrote sequentially at 904 MiB/s and did 1,600 appends with `fsync` per second. The store is not the limit: it does an order of magnitude more operations per second than the mount delivers. The limit is the number of requests an operation takes and the cost of each.

A real tree. `cp -a /usr` of this machine, 7.1 GiB in 166,656 entries with hard links, symlinks and extended attributes, into a volume over io_uring, then `sync`:

| Measure | firnfs | ext4 |
| --- | --- | --- |
| Copy and `sync` | 38 to 41 s | 25 to 29 s |
| `du` of the copy, cached | 1.8 to 1.9 s | 0.4 to 0.8 s |
| Fork the sealed volume, with the command's start-up | 3 ms | |
| `rm -rf usr/share/doc` in the fork | 0.2 s | |
| Unmount, which checkpoints | 1.3 s | |
| Mount | 1.1 s | |
| Server memory after the copy | 335 MiB | |

Every entry of the copy matched the ext4 copy in type, mode, owner, size, mtime, link count and the names it shares, symlink target, extended attributes and content, before and after the remount.

Tools. Run by hand here, not in CI, on a volume and then on a fork of it after sealing, with and without sharing: `git` clone, commit, `fsck` and `gc`; `cargo` building and testing a crate with its target directory on the volume; Python importing modules written after their directory was first listed; SQLite in WAL mode with 2,000-row transactions and an integrity check; a shared writable mapping; `flock` and `lockf`; and `tar` of `/usr/share/doc` out and back with every entry compared. All passed, and the sealed volume was unchanged afterwards. The Python step fails on the code as it was before directories had an mtime that moves.

Against overlayfs on ext4, which is what containers use today, nothing has been measured. What follows from the design: a lookup costs the same whatever the number of layers, and the first write to a large file copies one block map, not the file. Create and unlink will be slower, as they are against ext4.

Over `/dev/fuse` a round trip costs about 28 microseconds on this VM when the server wakes on another core, and about 3 on the same core. Over io_uring the server always answers on the caller's core. The cross-core cost is probably higher in a VM than on bare metal, so expect a smaller gain there.

Requests that only read share the lock. Two parallel cold reads of 768 MiB files ran at 920 to 970 MiB/s in total over io_uring, against 670 to 690 MiB/s when every request took the lock alone.

The kernel's writeback cache is off by default. With `--writeback-cache` the kernel batches small writes, and random 4 KiB overwrites rose to between 66,000 and 91,000 per second over io_uring. The kernel then also owns file times and sends them in requests of their own: create fell by about 20%, unlink by 35%, and append with `fsync` by 40%. firnfs already acknowledges a write without waiting for the device, so the second cache buys little elsewhere.

This VM's disk is a virtio device on a filesystem mounted `nobarrier`, so no flush reaches the device and `fdatasync` only waits for the writes. One direct 4 KiB write takes 39 microseconds here, a read 38, a 128 KiB write 60, and `fdatasync` after a direct write 1. So the commit numbers measure round trips, not flushes. On a drive without power-loss protection the commit rate is the flush rate.

A durable commit is one wave of writes and one flush. In one session the median `fsync` after a 512-byte append took 80 to 87 microseconds on firnfs and 71 to 72 on ext4; with two waves per commit it had been about 110 against 50. The write before it takes about 15 microseconds on firnfs and 2 on ext4, which is most of what is left of the gap in that row. BLAKE3 on one core here runs at about 1 GiB/s on inputs under 1 KiB, 4.6 on 4 KiB and 8 on 64 KiB and up. Hashing every written byte held sequential writes over io_uring to between 650 and 860 MiB/s; with the 128 KiB budget per batch they ran at 1,110 to 1,200 then.

A sequential write costs about 1.2 seconds of CPU per GiB in copies, against 0.25 for a plain file, and the device takes the same gigabyte in 0.24 seconds. So the copies, not the device or the commit, are what is left.

This is not yet competitive with a mature in-kernel filesystem for metadata-heavy or write-heavy work. Closing the gap further needs fewer requests per operation, direct I/O to the device so data is not copied through the page cache twice, and an engine that does not serialize every request behind one lock.

## Differences from POSIX

- A descriptor opened before a file's first change in its fork keeps reading the file the fork inherited, and a change through a read-only descriptor to such a file fails with `ESTALE`. See [Sharing between forks](#sharing-between-forks). `--unshared` has neither.
- Inode numbers are per volume. Two volumes show the same number for a file one was forked with, on one device number. Tools that walk several volumes at once and match files by device and inode will take a file and its fork's changed copy for one file.
- No rename or hard link from one volume to another.
- No atime: it is reported as mtime.
- Extended attributes are stored for any name but the two POSIX ACL ones, which are refused: an ACL would be stored and not enforced. A value is at most 64 KiB and a node's names at most 64 KiB together.
- No file locks beyond what the kernel does locally.
- A directory's link count is 1.
- Permission checks are done by the kernel (`default_permissions`).
- `fsync` on any file commits every pending operation of every volume, in order. There is one history, so one file cannot become durable ahead of an earlier operation on another.

Stronger than typical Linux filesystems:

- Every operation is crash-atomic, including multi-block writes.
- Write-then-rename is crash-safe without `fsync`.
- Nobody needs to `fsync` a parent directory.
- A crash leaves all volumes at one moment: a container's files and the layers under it never disagree about when the crash happened.

## Limits

- Metadata lives in memory: the trees, one extent per file block, and one byte per device block for the allocator (256 MiB per TiB). Measured with 200,000 empty files in 200 directories, that is about 575 bytes per file with its name, and a block of data adds 16 bytes. Forks share what they have not changed.
- A change to a directory copies its table of names if a fork shares it. A file's block map is shared in chunks of 2 MiB of file, so a change to a file copies 8 KiB and 8 bytes per 2 MiB of the file's length.
- A block map holds one entry per block, 4 MiB for a 1 GiB file, however few runs the file is in on the device.
- Operations of every volume wait while a checkpoint is in progress. They do not wait for a commit's flush, only for its two short steps.
- Changes run one at a time across all volumes. Reads run in parallel with each other, not with a change. One busy container slows the others.
- A checkpoint rewrites the metadata log: every volume as what sets it apart from its parent. Mount replays it. Both grow with what volumes changed, not with the number of forks or the amount of data.
- Space freed by an overwrite, a truncate, an unlink or a drop comes back at the next checkpoint. A full device triggers one.
- There is no accounting of what a volume holds alone. The snapshotter measures by walking.
- A snapshot's name and its volume are recorded in two places, containerd's database and the filesystem. A crash between the two can leave a volume no snapshot names. It is dropped when its number comes round again.
- A write that does not cover whole blocks reads the edge blocks first.
- A write that fills the device part-way fails with `ENOSPC` and can leave its first part applied.
- Each log half is 1/64 of the device, at least 1 MiB. What every volume changed has to fit in one half.
- Damage to the newest commit, as opposed to a crash, is not reported: recovery returns the commit before it. File data is checked only where the newest head vouches for it.
- Extended attributes live in memory and in the log whole, with the rest of the metadata.
- An unmount right after the last file is closed can be refused as busy and succeed a moment later. Seen once in CI with sharing on; the cause is not established.
- After the first I/O error the store stops writing to the device, and later mutations in every volume fail with `EIO`. A remount recovers the last commit. If the server dies, every container on it loses its root.
- Through FUSE, metadata operations are several times slower than an in-kernel filesystem. See [Performance](#performance).
- Kernels that speak a FUSE protocol older than 7.36 are not supported.

## Roadmap

The aim is a filesystem you can put data you care about on, and the best one to run containers from. It is neither yet. Until it is, the on-disk format and every interface may change, and this is the time to change them: what is listed first is what is cheap to fix now and hard to fix later.

Before the format is fixed:

1. Stored metadata. Today everything volumes changed has to fit in memory and in one log half, a mount replays the log, and a checkpoint rewrites it with operations waiting. A sealed volume never changes, so what it holds should be written once and never again: a checkpoint would then cost what open volumes changed. The shape memory already has suggests the shape for the device: the node trie and the block-map chunks written as blocks that name their children by address and digest, a checkpoint that writes the paths that changed, and a mount that reads the root and loads the rest when asked. What has to be proved is that reading such a block gives the level it was written from. This changes the format more than anything else here and needs a design first.
2. Access times, or a reasoned decision to stay without them. Hard links, extended attributes, device nodes and change times are in.
3. A second copy of the metadata, or a reasoned decision against one. Today one unreadable sector in the log or under both heads loses every volume.
4. Whether file data carries digests that are checked on read. They have to be per block and stored, at 32 bytes per 4 KiB.
5. Growing a filesystem. The head records the size the layout was made for and a mount refuses any other, so a resized image is refused, not misread. Growing needs a tool that rewrites the layout.

For containers:

1. Run real workloads on the snapshotter: image pulls, builds, many replicas of one image. Measure against overlayfs on ext4 and on xfs, memory included.
2. Per-volume accounting of space and inodes, kept by the core, so usage and quotas do not need a walk.
3. Directory tables that share structure the way the node trie and the block maps do, so the first change to a large directory in a fork copies a path, not the table. Block maps as runs, so a file laid out in one piece costs one entry.
4. Isolation between volumes: a lock per volume, and a commit that one tenant's `fsync` does not make every other tenant pay for.
5. Passthrough extent maps, once the kernel has them for block devices: reads would bypass the server and forks would share cached pages block by block, with an inode per fork and no retry.

Before it holds data you care about:

1. A checker and a salvage tool that reads what it can from an image recovery refuses.
2. Tests from outside: the POSIX test suites that apply, random file operations checked against a plain file for days, and crash runs on a real device.
3. A smaller unproved shell. Attributes, directory listings, inode allocation, the lock, and now the table of kernel ids and the copy on first write are trusted. The last two decide which bytes a container sees and deserve a model of their own.
4. Clear behaviour at the edges: a full device, an I/O error, a device that drops flushes.

Performance, each following from [Hardware assumed](#hardware-assumed):

1. Data writes outside the lock. A write leases free blocks under the lock, fills them without it, and records the operation under it.
2. Direct, asynchronous device I/O on a raw block device: data in chunks of 128 KiB, the log padded to 4 KiB, and a commit submitted as one wave.
3. The commit record at the end of the log write, in place of a separate head write.
4. Allocation per core, placement hints that keep the log and data apart on the device, and discard of freed blocks.
5. Node changes in place. An edit takes a node out of the trie and puts it back; with forks in mind that was the simple way to prove, and it costs unlink about 40% in the store alone.

## Name

Firn is snow that has survived a melt season and is compacting into glacier ice. Fresh snow is memory, each layer is a commit, and the ice below is the durable state, laid down in order. A sealed volume is ice too.

## License

MIT.
