# Roadmap

Nothing here has a date. Within a section the order is the order of work.

## What firnfs is for

A host that keeps many trees that are mostly the same: an image and its containers, a prepared environment and the sandboxes started from it, a database template and one copy per test. firnfs gives each a writable copy in constant time, shares unchanged files on the device and in the page cache, and backs the engine with machine-checked proofs.

Three things decide whether it is worth choosing over what exists.

- You can put data you care about on it. That is a claim about trust, and proofs of the core are one part of it. The rest is the unproved code around the core, bad media, and tests written by other people.
- A host can carry as much as it would on overlayfs. Today all metadata is in memory, one lock serves every volume, and a checkpoint stops them all.

- It is fast enough. firnfs is ahead where copies are involved and level at starting containers. It is two to seven times behind at trees of small files, because each request is a round trip to user space: see [performance.md](performance.md#summary).

The third decides who should use it today: work that forks often and writes into large files, such as a sandbox per task or a database per test, more than work that unpacks and removes trees all day. The first decides whether anyone should. The sections below are in that order, and the last gap is mostly a matter of fewer requests per operation.

## What can still change

The format is not fixed, and less of it needs fixing than it seems. A checkpoint rewrites all metadata, so a later version can read an old log and write the new encoding in one checkpoint. What cannot be migrated that way is the layout (two head slots, two log halves, data blocks) and anything stored per data block. Those decide the order of the first section.

## Trust

1. Metadata written as state, not as a plan of edits. A checkpoint today asks an unproved planner for edits that rebuild every volume, replays them into a second tree and compares. A wrong plan is caught and changes nothing, but the log is then never compacted and a full log stops writes. It is also why a checkpoint needs the metadata twice in memory and takes time in all of it. A node records the last volume that changed it, so a volume is its parent plus the nodes it owns and the inodes it removed. Encoding that needs no plan and no replay. In steps:
   1. State the crash theorem over states. It speaks of operation histories now, and every invariant of the store is phrased as a replay.
   2. A proved codec for one volume as its difference from its parent. The checkpoint writes it from the live tree. The planner and its failure mode go.
   3. A sealed volume's encoding is written once, into data blocks. The log keeps a table of volumes and the edits since. A checkpoint then costs what open volumes changed.
   4. The encoding as blocks that name their children by address and digest. A mount reads the root and loads the rest when asked, and metadata no longer has to fit in memory.
2. Digests of file data, checked on read. They are per block, so they belong to the layout: 32 bytes per 4 KiB, stored with the block map. Without them a flipped bit in a data block is returned as data.
3. A second copy of the metadata, or a reasoned decision against one. Metadata is small beside data, and losing it loses everything.
4. A model for the two unproved pieces that decide which bytes a reader sees: the table of kernel node ids, and the copy on first write through a fork. Then attributes, listings and inode allocation.
5. Tests from outside: the POSIX suites that apply, random file operations checked against a plain file for days, and crash runs on a real device.
6. A checker, and a salvage tool that reads what it can from an image recovery refuses.
7. Stated behaviour at the edges: a full device, an I/O error, a device that drops flushes.
8. The other names of a file a fork has just changed, redirected at once. Today they follow a moment later, see [limits.md](limits.md#page-sharing).

## Scale

1. Steps 3 and 4 above. They remove the checkpoint pause, the mount-time replay and the memory bound together.
2. A lock per volume, and a commit that one tenant's `fsync` does not make every tenant pay for.
3. Block maps as runs, so a file laid out in one piece costs one entry in memory, not 16 bytes per block. Directory tables that share structure the way the node map does, so the first change to a large directory in a fork copies a path.
4. Quotas. A volume's usage is a comparison with its parent today; a limit needs a running count.
5. Growing a filesystem. The head records the size the layout was made for and a mount refuses any other.
6. Access times, or a reasoned decision to stay without them.

## For sandboxes and containers

1. A snapshot of a volume in use. Today only a sealed volume forks, and sealing takes the volume away from whoever is writing to it. A sandbox that wants to save its state and go on needs the volume to stay writable under its name while a sealed copy appears beside it. The model orders volumes by number, parent below child, and this turns that around, so it starts in the model.
2. What a volume changed, as a list of paths. The comparison exists and is fast; `usage` only counts. A reviewer of an agent's work, or a build cache, wants the names.
3. A volume sent as its difference from its parent, and received on another host. It is the encoding of step 2 under Trust with a digest on it. Image distribution and backup follow.
4. Wider workloads on the snapshotter: image builds, many replicas of one image with memory measured, Docker and Kubernetes, rootless containers.
5. Passthrough extent maps, once the kernel has them for block devices: reads would bypass the server and forks would share cached pages block by block.

## Performance

### Fewer and cheaper requests

In the order the [container measurements](performance.md#containers) suggest:

1. A commit in one device write: the commit record at the end of the log write, chained by digest to the one before, in place of a separate head write. It is most of what an `fsync` costs the server. It changes what a head means, so it goes with step 1 under Trust.
2. Opens that need no answer under page sharing. Today each one is a round trip so that a first write can be turned back by name.
3. `copy_file_range` as shared blocks, so a copy of a large file inside a volume costs what a fork does and takes no space.
4. The requests the kernel sends on its own account: its stamp after every unlink, and the capability attribute it asks for before a write and after every change of owner. Nothing in the protocol turns them off today.

### In the server

1. One copy per read. The device read fills a buffer that is then copied into the reply.
2. Node changes in place. An edit takes a node out of the map and puts it back; that was the simple way to prove.

### In the store

Each follows from [the hardware assumed](design.md#hardware-assumed):

1. Data writes outside the lock. A write leases free blocks under the lock, fills them without it, and records the operation under it.
2. Direct, asynchronous device I/O on a raw block device: data in chunks of 128 KiB, the log padded to 4 KiB, and a commit submitted as one wave.
3. Allocation per core, placement hints that keep the log and data apart on the device, and discard of freed blocks.

## Housekeeping

The volume, overlayfs and `/usr` tables in [performance.md](performance.md) come from scripts run by hand. `bench/cases.sh` and the container test reproduce the others.
