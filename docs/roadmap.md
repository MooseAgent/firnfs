# Roadmap

Nothing here has a date. Within a section the order is the order of work.

## What firnfs is for

A host that keeps many trees that are mostly the same: an image and its containers, a prepared environment and the sandboxes started from it, a database template and one copy per test. firnfs gives each a writable copy in constant time, shares unchanged files on the device and in the page cache, and backs the engine with machine-checked proofs.

Three things decide whether it is worth choosing over what exists.

- You can put data you care about on it. That is a claim about trust, and proofs of the core are one part of it. The rest is the unproved code around the core, bad media, and tests written by other people.
- It is as fast as the machine and the kernel allow. Today's numbers are where the code is, not where the design ends. Each row firnfs loses has a cause that is written down in [performance.md](performance.md#where-the-time-goes), and the target for a row is what its cause leaves when removed, not a ratio we have got used to.
- A host can carry as much as it would on overlayfs. Today all metadata is in memory, one lock serves every volume, and a checkpoint stops them all.

## What can still change

The format is not fixed, and less of it needs fixing than it seems. A checkpoint rewrites all metadata, so a later version can read an old log and write the new encoding in one checkpoint. What cannot be migrated that way is the layout (two head slots, two log halves, data blocks) and anything stored per data block. Those decide the order of the first section.

## Trust

1. Metadata written as state, on an invariant that does not mention data bytes. Two things are wrong with a checkpoint today and they have one root.

   It asks an unproved planner for edits that rebuild every volume, replays them into a second tree and compares. A wrong plan is caught and changes nothing, but the log is then never compacted and a full log stops writes. It also holds the lock for all of it: with 300,000 files that is 0.7 to 0.9 s, of which planning is 83 ms, encoding 26, hashing 5 and the replay about 270.

   The root is how the store states its invariant: the tree, read through the bytes now on the device, equals the replay of the log read through the same bytes. Nothing built outside one call under the lock can be trusted after it, because the bytes may have moved, and it is unproved code that carries the result from one call to the next. We tried three designs against this (a checkpoint built in the background, a sealed volume's tree carried into the next checkpoint, a tree decoded from its own encoding) and each stops at the same place.

   In steps:
   1. State the tree against a model whose files are maps of blocks, with no device in it. Bytes enter once, at the top, where the store's view is that model read through the device. Replay, comparison and the image's invariant become facts about structure.
   2. A checkpoint built outside the lock. The store hands out a copy of its tree, which costs a reference, and takes back the new log with the edits made meanwhile replayed onto it. The job is tied to the store by the digest of the log it started from, which the proof can use: it already assumes nobody finds two logs with one digest. The pause becomes what changed during the build.
   3. A sealed volume carried over. It never changes, so its part of the log and its tree go into the next checkpoint as they are. A checkpoint then costs what open volumes hold.
   4. A proved codec for one volume as its difference from its parent: a node records the last volume that changed it, so that is the nodes it owns and the inodes it removed. The planner and its failure go.
   5. A sealed volume's encoding written once, into data blocks, as blocks that name their children by address and digest. A mount reads the root and loads the rest when asked, and metadata no longer has to fit in memory.

   None of this slows a request: a request appends to the log as it does now. Checkpoints, mounts and memory are what change.
2. Digests of file data, checked on read. They are per block, so they belong to the layout: 32 bytes per 4 KiB, stored with the block map. Without them a flipped bit in a data block is returned as data.
3. A second copy of the metadata, or a reasoned decision against one. Metadata is small beside data, and losing it loses everything.
4. A model for the two unproved pieces that decide which bytes a reader sees: the table of kernel node ids, and the copy on first write through a fork. Then attributes, listings and inode allocation.
5. Tests from outside. pjdfstest runs by hand today ([limits.md](limits.md#limits-against-posix)); it belongs in CI, with the other POSIX suites that apply, random file operations checked against a plain file for days, and crash runs on a real device.
6. A checker, and a salvage tool that reads what it can from an image recovery refuses.
7. Stated behaviour at the edges: a full device, an I/O error, a device that drops flushes.
8. The other names of a file a fork has just changed, redirected at once. Today they follow a moment later, see [limits.md](limits.md#page-sharing).

## Against POSIX

POSIX is the boundary ([limits.md](limits.md)). What it requires and firnfs does not do is work to finish, in this order. What it allows and ext4 does differently stays as it is unless it costs users more than it gives.

1. A listing that cannot miss a name: names with one hash get positions of their own.
2. Access times as far as a server can keep them. A time set by `utimensat` can be stored and reported, and that is ours to do. A read from the kernel's cache never reaches the server, so marking reads needs the kernel to say so.
3. A device number per volume, so that a file and its changed copy in a fork have different identities. The kernel can mount a directory of a FUSE filesystem as a filesystem of its own (`FUSE_SUBMOUNTS`); that this fits volumes is our reading and has not been tried.
4. `posix_fallocate` that reserves, or that refuses. A reservation is a count of blocks held back for a file, recorded like any other change.
5. The three that come with page sharing. One is item 8 under Trust. The other two, a descriptor that outlives a file's first change in a fork, follow from giving forks one inode in the kernel, and need the kernel to share pages between inodes instead.

## Scale

1. Steps 2 to 5 above. They remove the checkpoint pause, the mount-time replay and the memory bound, in that order.
2. A lock per volume, and a commit that one tenant's `fsync` does not make every tenant pay for. Two parts of this are done: a request no longer waits for another tenant's flush on its core, and lookups in one directory no longer queue in the kernel ([performance.md](performance.md#copies-and-the-lock)). What is left is the lock itself.
3. Reads that copy outside the lock. A read holds the lock, shared, while it reads the device and copies, and a waiting change holds back everything behind it. Beside a reader of an uncached file, an empty create takes 39 µs where it takes 14 alone, and the server spends 14 µs in it where it spends 2. Reading the device first and copying under the lock brought that to 24 to 31 µs and cost the reader a fifth of its speed, so it is not in the code. The read has to find its blocks under the lock and copy outside it, with checkpoints held off meanwhile, since a checkpoint is the only thing that frees a block. That last fact is how the store is built and is not a theorem yet; the read should not leave the proof before it is one.
4. Block maps as runs, so a file laid out in one piece costs one entry in memory, not 16 bytes per block. Directory tables that share structure the way the node map does, so the first change to a large directory in a fork copies a path.
5. Quotas. A volume's usage is a comparison with its parent today; a limit needs a running count.
6. Growing a filesystem. The head records the size the layout was made for and a mount refuses any other.

## For sandboxes and containers

1. A snapshot of a volume in use. Today only a sealed volume forks, and sealing takes the volume away from whoever is writing to it. A sandbox that wants to save its state and go on needs the volume to stay writable under its name while a sealed copy appears beside it. The model orders volumes by number, parent below child, and this turns that around, so it starts in the model.
2. What a volume changed, as a list of paths. The comparison exists and is fast; `usage` only counts. A reviewer of an agent's work, or a build cache, wants the names.
3. A volume sent as its difference from its parent, and received on another host. It is the codec of step 4 under Trust with a digest on it. Image distribution and backup follow.
4. A volume read out as a stream. A layer goes in as one tar stream today ([design.md](design.md#layers-as-streams)); committing a container as a layer, and a build that exports one, still walk the mount file by file. The same file that takes a tar can give one, of the volume or of its difference from its parent.
5. A stream into a volume that is in use. Today the kernel must hold nothing of the volume. With a message to the kernel for every changed name a live sandbox could take an archive the same way.
6. Wider workloads on the snapshotter: image builds, many replicas of one image with memory measured, Docker and Kubernetes, rootless containers.

## Performance

The measure is what an operation has to cost, worked out from its parts, against what it costs. [performance.md](performance.md#what-an-operation-is-made-of) has the parts: a request takes 3 to 4 microseconds to cross when caller and server share a core, the server takes 0.5 to 5 to answer, and the kernel decides how many requests an operation is.

| Operation | Today | Same requests, server at 1 µs each | With the kernel changes below | ext4 |
| --- | --- | --- | --- | --- |
| Create, write 4 KiB, close | 31 µs, 6 waited for | about 29 | about 14, 3 waited for | 9 |
| Create empty, close | 16 µs, 3 | about 14 | about 9, 2 | 4 to 5 |
| Unlink | 14 to 15 µs, 3 | about 13 | about 6, 1 | 4 to 6 |
| Open, read, close, cached | 7 µs, 1 | 7 | 2, none | 2 |
| Open, append, close | 21 µs, 4 | about 21 | about 9, 1 | 4 |

The third and fourth columns are arithmetic on the measured parts, not measurements. The fourth assumes changes 2, 3, 4 and 6 below.

### In the kernel

Most of the distance to ext4 on small files is requests the protocol sends and firnfs cannot decline. Each of these is a change to `fs/fuse` that has to be written, tested on a patched kernel and sent upstream; none is started.

1. Wake the caller on the core where the reply is written. Today the scheduler may move it, and firnfs works around that with the scheduling class of its threads and a watchdog: see [performance.md](performance.md#the-round-trip).
2. When a directory's entries change, drop its times and size, not its owner and mode. This removes the request for a directory's attributes after every create, unlink and rename in it.
3. Let a server say that it tracks capabilities, and then keep the fact that a file has none across replies that carry attributes.
4. Send a file's times with the write that changed them, and not at all for a file with no names left.
5. Create without a lookup first.
6. No open and no release for a file the server has marked as needing neither, so page sharing does not cost a round trip per open.
7. Extent maps: the server tells the kernel where a file's blocks are and the kernel reads and writes them itself. Reads and writes of file data then never reach the server, and forks share cached pages block by block. Work on this exists for block devices; its state is not checked here.
8. Keep a file's block count across a close that wrote nothing. Under the writeback cache every `close` drops it (`fuse_flush`), so the next `stat` of that file is a request. A cached Python start sends 160 requests for attributes, one per file it opens, and this is our reading of why.
9. Let a server say it has no ioctls for files. Python asks every file it opens whether it is a terminal, which is a round trip here and a constant on a kernel filesystem.

### Fewer and cheaper requests

1. A commit in one device write. Today a commit of a small write puts three things in three places, the data, the log's tail and a head, and flushes. Here one region written and flushed takes 44 to 53 µs and three take 61 to 80, and the server's `fsync` takes about 110. The commit record can go at the end of the log write, chained by digest to the one before, in place of the head, and a small write's data can go into the log beside its record and move to a block of its own at the next checkpoint. A database commit is then one sequential write and a flush, which is what it is on ext4. It changes what a head means and rewrites the crash proofs, about 2,000 lines, so it goes with step 1 under Trust.
2. `copy_file_range` as shared blocks, so a copy of a large file inside a volume costs what a fork does and takes no space.
3. The server's time per request, 2 to 3 µs for a create or an unlink and 3 to 5 for a small write. An edit takes a node out of the map and puts it back, and a directory's table is a tree of small allocations.
4. One copy per read. The device read fills a buffer that is then copied into the reply.

### In the store

Each follows from [the hardware assumed](design.md#hardware-assumed):

1. Data writes outside the lock. A write leases free blocks under the lock, fills them without it, and records the operation under it. The record has to know that the blocks hold what was written, across calls, which is the same obstacle as step 1 under Trust and comes after it.
2. Direct, asynchronous device I/O on a raw block device: data in chunks of 128 KiB, the log padded to 4 KiB as data already is, and a commit submitted as one wave.
3. Allocation per core, placement hints that keep the log and data apart on the device, and discard of freed blocks.

### Without io_uring

The kernel has io_uring for FUSE off by default, and over `/dev/fuse` an empty create takes about 100 µs here where io_uring takes 16: the kernel hands a request to whichever server thread has waited longest, on whatever core that is. Nothing the server controls was found to change this. The mount says so when it falls back.

## Housekeeping

The volume, overlayfs and `/usr` tables in [performance.md](performance.md) come from scripts run by hand. `bench/cases.sh` and the container test reproduce the others.
