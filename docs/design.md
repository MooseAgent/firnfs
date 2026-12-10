# Design

## Overview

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

The choices follow from current hardware. Memory is large enough to hold the metadata of a big tree, so lookups never touch the device. Flash has no seek cost, so data goes wherever a free run is, and never overwriting in place costs nothing. The expensive device calls are a flush and a round trip that has to wait for another, so a commit is one wave of writes and one flush, shared by many operations. See [Hardware assumed](#hardware-assumed) below.

## Sharing between forks

A container host runs many forks of a few sealed volumes. Three things should cost what the forks changed and nothing more: time to fork, memory, and the kernel's page cache.

Time and memory follow from the trie. A fork takes a reference to its parent's root. A change copies the path to one node, at most eleven levels of 64 pointers, and the node. A file's node holds its block map in chunks of 512 blocks, shared the same way, so a write copies one chunk. File blocks are never copied: a fork's file names the same extents until a write replaces some of them with new blocks. Measured here: 1,000 forks of a volume with 30,000 files took 75 microseconds each, most of it the commit, and added no measurable memory. A mount with those 1,000 forks present is ready in 0.14 seconds.

The page cache is the hard one. The kernel caches pages per inode, so forks share pages only if they share inodes, and a FUSE request names an inode, not the path that led to it. firnfs gives a directory the id (volume, inode) and anything else the id (owner, inode). A file no fork has changed then has one id in every fork and its pages are cached once. `mincore` in the tests shows a page read through one fork resident when the file is opened through another.

The first change through a fork has to give that fork its own file, and the request for it names only the shared inode. firnfs answers `ESTALE`. The kernel then looks the name up again and retries, which is how it treats a file handle that has gone stale on a network filesystem. That lookup names the directory, so it names the fork, and firnfs makes the file the fork's own before it answers: one logged operation that copies no data. The retry lands on the new inode. The lookup and the refused request come from the same thread, which is how they are matched.

What this costs:

- The server has to answer `open`, which it otherwise leaves to the kernel. That is one more round trip per open and one for the close. `--unshared` turns sharing off and gets them back. See [performance.md](performance.md).
- A descriptor opened before a file's first change in its fork keeps reading the shared file. A file's first change behaves like a replacement by rename, with the inode number kept. overlayfs has the same property for memory maps. Every later open sees the fork's file, and so does every other name of it: the kernel is told to drop them.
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
| The VM used for [the measurements](performance.md) | 39 µs | none is sent | the same as a network volume |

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
