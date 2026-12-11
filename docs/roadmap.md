# Roadmap

firnfs should become a filesystem you can put data you care about on, and a good one to run containers from. The on-disk format and the interfaces may still change, so what is cheap to fix now and hard to fix later comes first. Within a section the order is the order of work. Nothing here has a date.

## Before the format is fixed

1. Stored metadata. Today everything volumes changed has to fit in memory and in one log half, a mount replays the log, and a checkpoint rewrites it with operations waiting. A sealed volume never changes, so what it holds should be written once: a checkpoint would then cost what open volumes changed. The shape memory already has suggests the shape for the device: the node trie and the block-map chunks written as blocks that name their children by address and digest, a checkpoint that writes the paths that changed, and a mount that reads the root and loads the rest when asked. What has to be proved is that reading such a block gives the level it was written from. This changes the format more than anything else here and needs a design first.
2. Access times, or a reasoned decision to stay without them.
3. A second copy of the metadata, or a reasoned decision against one.
4. Whether file data carries digests that are checked on read. They have to be per block and stored, at 32 bytes per 4 KiB.
5. Growing a filesystem. The head records the size the layout was made for and a mount refuses any other, so a resized image is refused, not misread. Growing needs a tool that rewrites the layout.

## For containers

1. Wider workloads on the snapshotter: image builds, many replicas of one image with memory measured, Docker and Kubernetes, rootless containers. Unpack, container churn, an interpreter and PostgreSQL run in CI today.
2. Quotas. A volume's usage is a comparison with its parent that takes time in what differs. A limit needs it kept as a running count.
3. Directory tables that share structure the way the node trie and the block maps do, so the first change to a large directory in a fork copies a path, not the table. Block maps as runs, so a file laid out in one piece costs one entry.
4. Isolation between volumes: a lock per volume, and a commit that one tenant's `fsync` does not make every other tenant pay for.
5. Passthrough extent maps, once the kernel has them for block devices: reads would bypass the server and forks would share cached pages block by block, with an inode per fork and no retry.

## Before it holds data you care about

1. A checker, and a salvage tool that reads what it can from an image recovery refuses.
2. Tests from outside: the POSIX test suites that apply, random file operations checked against a plain file for days, and crash runs on a real device.
3. A smaller unproved shell. Attributes, directory listings, inode allocation, the lock, the table of kernel ids and the copy on first write are trusted. The last two decide which bytes a container sees and deserve a model of their own.
4. Clear behaviour at the edges: a full device, an I/O error, a device that drops flushes.
5. The benchmark scripts in the repository, so every number in [performance.md](performance.md) can be reproduced.

## Performance

### Fewer and cheaper requests

In the order the [container measurements](performance.md#containers) suggest:

1. The kernel's writeback cache as the default. It removes the two requests that follow every write and batches small writes, and it is the largest single gain measured. First the link count that reads wrong under it has to be found, and the set-id rules checked against a kernel that holds writes back.
2. A commit in one device write: the commit record at the end of the log write, in place of a separate head write. It is most of what an `fsync` costs the server.
3. Directory entries returned with their attributes on a first listing, and no `opendir` at all, which needs a way to tell the kernel that the list of volumes changed.
4. `copy_file_range` as shared blocks, so a copy inside a volume costs what a fork does.
5. Opens that need no answer under page sharing. Today each one is a round trip so that a first write can be turned back by name.

### In the server

1. One copy per read. The device read fills a buffer that is then copied into the reply.
2. A node map as deep as its largest inode needs. It is eleven levels for every inode today, and each level holds two vectors of which one is used.
3. Node changes in place. An edit takes a node out of the trie and puts it back; with forks in mind that was the simple way to prove, and it costs unlink about 40% in the store alone.

### In the store

Each follows from [the hardware assumed](design.md#hardware-assumed):

1. Data writes outside the lock. A write leases free blocks under the lock, fills them without it, and records the operation under it.
2. Direct, asynchronous device I/O on a raw block device: data in chunks of 128 KiB, the log padded to 4 KiB, and a commit submitted as one wave.
3. Allocation per core, placement hints that keep the log and data apart on the device, and discard of freed blocks.
