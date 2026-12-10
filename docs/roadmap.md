# Roadmap

The aim is a filesystem you can put data you care about on, and a good one to run containers from. It is neither yet. Until it is, the on-disk format and every interface may change, and this is the time to change them: what is listed first is what is cheap to fix now and hard to fix later.

## Before the format is fixed

1. Stored metadata. Today everything volumes changed has to fit in memory and in one log half, a mount replays the log, and a checkpoint rewrites it with operations waiting. A sealed volume never changes, so what it holds should be written once and never again: a checkpoint would then cost what open volumes changed. The shape memory already has suggests the shape for the device: the node trie and the block-map chunks written as blocks that name their children by address and digest, a checkpoint that writes the paths that changed, and a mount that reads the root and loads the rest when asked. What has to be proved is that reading such a block gives the level it was written from. This changes the format more than anything else here and needs a design first.
2. Access times, or a reasoned decision to stay without them.
3. A second copy of the metadata, or a reasoned decision against one. Today one unreadable sector in the log or under both heads loses every volume.
4. Whether file data carries digests that are checked on read. They have to be per block and stored, at 32 bytes per 4 KiB.
5. Growing a filesystem. The head records the size the layout was made for and a mount refuses any other, so a resized image is refused, not misread. Growing needs a tool that rewrites the layout.

## For containers

1. Run real workloads on the snapshotter: image pulls, builds, many replicas of one image. Measure against overlayfs on ext4 and on xfs, memory included.
2. Per-volume accounting of space and inodes, kept by the core, so usage and quotas do not need a walk.
3. Directory tables that share structure the way the node trie and the block maps do, so the first change to a large directory in a fork copies a path, not the table. Block maps as runs, so a file laid out in one piece costs one entry.
4. Isolation between volumes: a lock per volume, and a commit that one tenant's `fsync` does not make every other tenant pay for.
5. Passthrough extent maps, once the kernel has them for block devices: reads would bypass the server and forks would share cached pages block by block, with an inode per fork and no retry.

## Before it holds data you care about

1. A checker and a salvage tool that reads what it can from an image recovery refuses.
2. Tests from outside: the POSIX test suites that apply, random file operations checked against a plain file for days, and crash runs on a real device.
3. A smaller unproved shell. Attributes, directory listings, inode allocation, the lock, the table of kernel ids and the copy on first write are trusted. The last two decide which bytes a container sees and deserve a model of their own.
4. Clear behaviour at the edges: a full device, an I/O error, a device that drops flushes.

## Performance

Each follows from [the hardware assumed](design.md#hardware-assumed).

1. Data writes outside the lock. A write leases free blocks under the lock, fills them without it, and records the operation under it.
2. Direct, asynchronous device I/O on a raw block device: data in chunks of 128 KiB, the log padded to 4 KiB, and a commit submitted as one wave.
3. The commit record at the end of the log write, in place of a separate head write.
4. Allocation per core, placement hints that keep the log and data apart on the device, and discard of freed blocks.
5. Node changes in place. An edit takes a node out of the trie and puts it back; with forks in mind that was the simple way to prove, and it costs unlink about 40% in the store alone.
