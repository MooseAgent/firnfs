# Design

firnfs keeps metadata in memory and treats the device as a log of operations plus a pool of data blocks. This document describes the on-disk format, how a write becomes durable, how forks share memory and cached pages, and the hardware the choices assume.

## Volumes

A device holds volumes. A volume is a directory tree with its own inode numbers. Three operations manage them:

- `Fork` makes a new volume that starts as a copy of a sealed one.
- `Seal` makes a volume read-only for good.
- `Drop` removes a volume once its forks are gone.

Volume 0 is sealed and empty, so forking it makes an empty volume. All volumes share one log, one allocator and one history.

## On-disk format

A device is two head slots, an operation log in two halves, and data blocks. It is an image file or a block device. The trees themselves are not stored: memory holds them, and a mount rebuilds them from the log. All integers are little-endian.

```
0          4096       8192
+----------+----------+--------------+--------------+----------------------+
| head 0   | head 1   | log half 0   | log half 1   | data blocks          |
| 4096 B   | 4096 B   |              |              | 4096 B each          |
+----------+----------+--------------+--------------+----------------------+
```

Each log half is 1/64 of the device, at least 1 MiB and at most a quarter. Only one half is in use at a time. The other holds a copy of the log in use, or the next log while a checkpoint is being written.

A head is 160 bytes, stored twice in its slot, half a block apart. Each slot has a block to itself, so writing one cannot tear the other.

```
offset  bytes  field
     0      8  magic   "firnfs", NUL, format version (9)
     8      8  seq     larger is newer
    16      8  half    log half in use
    24      8  len     committed bytes of the log
    32      8  safe    log below this was durable before this head
    40      8  size    device size at mkfs
    48      8  flags   features a reader must know (none yet)
    56      8  base    log length the last checkpoint left
    64     32  log     BLAKE3 of the committed log
    96     32  data    BLAKE3 of the data this head's batch wrote
   128     32  seal    BLAKE3 of bytes 0 to 128
```

A torn head fails its seal and is not a head. A mount refuses a device whose size differs from `size`, since the layout follows from it, and a filesystem with a flag it does not know.

The log is a sequence of records, one per operation. A record is a fixed part and two byte strings, `s` and `t`. The fixed part is 41 bytes, or 73 for the three operations that carry a node's whole attributes: creating a file, creating a directory, and setting attributes.

```
offset  bytes  field
     0      1  tag     which operation
     1      8  vol     volume acted on, or made by a fork
     9      8  a       a number the tag gives meaning to, such as an inode
    17      8  b       another, such as an offset
    25      4  length of s
    29      4  length of t
    33      8  time, or mtime
    41      8  ctime                    only in the long form, from here
    49      8  atime
    57      8  mode and device number
    65      8  owner and group
```

A write's record holds where its data is, never the data: `s` is a list of runs on the device, 16 bytes each (address, length), laid end to end from the write's offset. `t` is a CRC-32C for every block the write filled, 4 bytes each. Every run but the last is a whole number of blocks. A write into scattered free blocks is still one record.

A checksum covers the bytes that were written into the block and not the zeros after them, since only the bytes are vouched for by the commit. It is checked when a block is read from the device, and always over all of it, so a read of part of a block reads the block.

## How a write becomes durable

### Write

A write first puts its bytes into free blocks, then updates the in-memory block map and queues one small record that names the runs. The record carries no data.

The device gets whole blocks: a write that ends inside a block is followed by zeros to the block's end, in the same device write. The block is the file's alone, so the zeros change nothing a reader can see. Without them the host has to read a block before it changes part of it, which costs a device read per small file whenever the block is not in the host's cache.

Writes that touch are gathered in memory and leave in pieces of up to 256 KiB, most of them from a thread of their own. To the store they are written and not flushed, which is what the proofs assume of any write before a flush, so gathering changes nothing in them. A flush sends what is left first.

Nothing is overwritten in place. Overwriting a block allocates a new one. Blocks are freed only at a checkpoint, so every block the durable history refers to stays intact until the head has moved past that history.

### Commit

Each successful operation is appended, encoded, to a pending buffer. A commit appends that buffer to the log, writes a head, and flushes once. There are two head slots, and a commit writes the one that does not hold the newest head.

The flush runs outside the store. Operations go on meanwhile and collect in the next batch. Their data lands only in free blocks, so it cannot disturb the batch being flushed.

One batch is in flight at a time, but an `fsync` does not wait for a turn to flush. It waits for flushes that begin after it arrived, whoever starts them (`engine/turns.rs`). One is enough if it takes everything pending, and two always are, because what a flush leaves out for [want of a digest](#what-gets-hashed) the next one takes. So callers that arrive during a flush share the ones after it, and none can lose the race for a turn again and again. With a flush of 100 µs, one thread that appends 512 bytes and calls `fsync` does so 4,500 times a second, 16 threads together 20,700 times.

### Writers faster than the device

There is one history, so an `fsync` waits for everything written before it, in any volume. Data goes to free blocks as it arrives, through the host's page cache if the image is a file, and what has piled up there decides how long the next flush takes. Four programs streaming 1 MiB writes made a small `fsync` beside them wait 1.5 to 2.2 s at the median.

So there is a window on the bytes that are written and not flushed, as a network connection has one on what is sent and not acknowledged (`engine/pace.rs`). A write that finds it full waits before it is applied, and a flush that lands lets the next ones in. A flush begins once half a window waits for one, and the other half fills while it runs. The time a flush took sizes the window to what the device takes in 50 ms. One flush widens it by at most a quarter and narrows it by at most three quarters.

The window is never narrower than 8 MiB. Half of that still shows how fast the device is, so writers are back at the device's rate as soon as a device or a server that stood still goes on. Holding writers to an estimated rate does not have this property: a low estimate makes small flushes, and a small flush cannot show that the device is faster.

A write of up to 64 KiB may go over the window by an eighth of it: it adds little, and would otherwise wait as long as a large one. A larger one goes behind those that wait already.

On a modelled device of 400 MB/s, four streams get 397 to 399 MB/s, and a small `fsync` beside them waits 84 ms at the median and 99 at the 99th percentile. Over io_uring it is 102 and 139.

### Requests that wait

A write can wait for the window. A change refused for space can wait for the blocks of a file that was just removed, because the kernel holds on to the file for a moment. Neither keeps a thread that reads `/dev/fuse`. There are eight of them, and if all eight waited, nobody would read the message that ends the wait.

Instead the server says "not now" and has changed nothing. The transport keeps the request and brings it again every 2 ms, from one thread and in the order the requests came (`firn-fuse/src/later.rs`). Beside 32 streams on the device above, a read, a lookup and a create take 0.1 to 0.3 ms at the median.

Over io_uring a request is bound to its place in the queue until it is answered, so its thread waits with it. A core has four of them: see [Concurrency](limits.md#concurrency).

A change waits for space while blocks come back or writes land, and for 5 s at most. There is a circle to avoid. The kernel sends 16 cached writes at a time and says that a file is closed only after the writes it queued before, so 16 writes that wait for the space of a closed and removed file wait for themselves. Two rules prevent it. While removed files hold blocks and there is less room than the device fills in a second, no write waits for the window. And if nothing has moved for 100 ms, cached writes may take what was promised to removed files.

### Recovery

A crash can leave the new head with only part of its batch. Recovery takes the newest head whose digests match the device, and otherwise the other head, whose batch an earlier flush made durable. It then replays the log. It reads file data only for the newest batch, to check its digest.

So one flush per commit is enough: the digests tell a whole batch from a torn one. That is all a digest is used for. It makes nothing durable.

### What gets hashed

A digest costs time per byte. The alternative, waiting for a flush before writing the head, costs time per commit. So a batch hashes at most 128 KiB of data, about what one core hashes during a device round trip. A write beyond that is not hashed. It rides the next flush, and the commit after that flush takes it with no digest, because its data is already durable.

A large write followed by `fsync` therefore takes two flushes and no hashing. A small one takes one flush and a short hash.

### Checkpoint

A checkpoint keeps the log short and frees blocks. It writes a log that rebuilds the current volumes, each volume as a fork of its parent followed by what sets it apart, into the half that is not in use. A head that names it makes it the log, and every block the new log does not name is free.

It is built while requests go on, by a thread that yields to them:

1. Under the lock, the store hands out its volumes, which costs a reference, and notes from then on what changes.
2. Without the lock, the new log is encoded, replayed into a second set of volumes and compared with the first. The planner that chooses the records has no proof, and this is what judges it.
3. The new log goes to the device in pieces, a lock hold each.
4. What changed meanwhile is added, again without the lock, until less than 64 KiB is missing.
5. Under the lock, the last of it is added and flushed, the head is written and flushed, and the second set of volumes takes the place of the first.

Requests wait for steps 1 and 5. Step 5 is the longer one, 1.6 to 2.2 ms with 300,000 files. The same checkpoint in one go holds the lock for 0.6 s.

One starts when the log has grown to twice what the last one left and a quarter of a log half more, the quarter held between 1 MiB and 32 MiB, or is half way from there to full, or when more blocks wait to be freed than are free. If the log or the data region fills up first, a checkpoint is made in one go and everything waits for it. A longer log costs nothing until the next mount, which replays it at about 12 ms per MiB. Replay marks every block the log names as used, so a mount then counts the blocks the volumes own, and the rest are again waiting to be freed. The head keeps the length the last checkpoint left, so the rule holds across mounts.

### The second copy

Losing the log loses every volume, and the log is small, so it is kept twice. The copy follows the log into the half not in use, in pieces of 128 KiB: a full piece is copied within a few commits, and the last, partial one after a second without changes and at an unmount. Copying a piece compares it first, so the log is also read back once and damage under a mount is noticed; the server then writes the log anew from memory.

While a checkpoint is being written its log takes the place of the copy, and the new log is copied after the switch.

At a mount, if the newest head's log does not match its digest, damaged pieces are put back from the copy, if the result matches. Recovery then reads the device as if nothing had happened. File data has one copy: a second would double every write, and a mirror below firnfs can do that.

### Why this shape

The choices follow from current hardware. Memory is large enough to hold the metadata of a big tree, so lookups never touch the device. Flash has no seek cost, so data goes wherever a free run is, and never overwriting in place costs nothing. The expensive device calls are a flush and a round trip that has to wait for another, so a commit is one wave of writes and one flush, shared by many operations. See [Hardware assumed](#hardware-assumed).

### Space that is promised

`posix_fallocate` has to make sure that a later write into the range finds room. A block of a file is therefore one of three things: written, a hole, or a hole whose block is promised. A promised block reads as zeros, has no place on the device, and is not free for anyone else. The first write to it takes any free block. The promise is in the log and holds across a mount. It ends with a truncation, a punched hole, the file, or the seal of the volume, after which nobody writes there.

## Sharing between forks

A container host runs many forks of a few sealed volumes. Three things should cost what the forks changed and nothing more: time to fork, memory, and the kernel's page cache.

### Time and memory

A volume's nodes are a 64-way trie behind shared pointers. A fork takes a reference to its parent's root. A change copies the path to one node and the node. The trie is as deep as the volume's largest inode number needs: four levels of 64 pointers up to 16 million, eleven at most.

A file's node holds its block map, a tree over block numbers shared the same way. Its leaves hold 256 blocks, which is 1 MiB of file, and its branches are 16 wide, so a write copies one leaf and the few branches above it. A hole is not in the tree: a file of 1 TiB that holds one block has a map with one entry. File blocks are never copied: a fork's file names the same extents until a write replaces some of them with new blocks.

Measured: 1,000 forks of a volume with 30,000 files took 75 microseconds each, most of it the commit, and added no measurable memory. A mount with those 1,000 forks present is ready in 0.14 seconds.

### The page cache

The kernel caches pages per inode, so forks share pages only if they share inodes. A FUSE request names an inode, not the path that led to it.

firnfs gives a directory the id (volume, inode) and anything else the id (owner, inode), where the owner is the volume that last changed the node. A file no fork has changed then has one id in every fork, and its pages are cached once. A test uses `mincore` to show a page read through one fork resident when the file is opened through another.

### The first change in a fork

The first change through a fork has to give that fork its own file, and the request for it names only the shared inode. firnfs answers `ESTALE`. The kernel then looks the name up again and retries, which is how it treats a file handle that has gone stale on a network filesystem.

That lookup names the directory, so it names the fork. firnfs makes the file the fork's own before it answers: one logged operation that copies no data. The retry lands on the new inode. The lookup and the refused request come from the same thread, which is how they are matched.

### What sharing costs

- The server has to answer `open`, which it otherwise leaves to the kernel. That is one more round trip per open and one for the close. See [performance.md](performance.md).
- A descriptor opened before a file's first change in its fork keeps reading the shared file. A file's first change behaves like a replacement by rename, with the inode number kept. overlayfs documents the same behaviour for shared memory maps. Every later open sees the fork's file, and so does every other name of it once the kernel has dropped them, a moment later: see [limits.md](limits.md#page-sharing).
- A change through a descriptor that was opened read-only, such as `fchmod`, fails with `ESTALE` on a file its fork has not changed. The kernel retries by path only. The same goes for a path through `/proc/self/fd` to a descriptor opened with `O_PATH`, which is how `systemd-tmpfiles` changes modes and owners: a `z` line for a file that came with the image fails. Changes to directories, and to files the fork has already changed, are not affected.
- A file's first change gives its name a new kernel inode, and the kernel takes off whatever was mounted on the old one, as it does when a file on a network filesystem is replaced under a mount. Docker and Kubernetes mount `/etc/hosts`, `/etc/resolv.conf` and `/etc/hostname` over files in the root. A write from inside the container goes to the mounted file and leaves the one underneath alone. A write to the file underneath, from the host through the volume's directory, takes the container's mount off.
- Two forks that lock an inherited file through read-only descriptors lock one kernel inode, and so each other. A lock taken through a descriptor opened for writing is the fork's own.
- The server must run in a PID namespace that can see the callers. Otherwise it cannot match the two requests, and the first write to a shared file fails.

`firnfs mount --unshared` gives every fork its own inodes and has none of these costs. Forks then cache the same file once each.

### Alternatives

FUSE passthrough to a backing file shares the backing file's cache, but the kernel ties an inode to one backing file while it is open, so a writer cannot switch it under a reader.

Extent maps for passthrough (FUSE 7.47) would share at block granularity with an inode per fork, which is the better answer. So far they work on DAX devices only.

## What the kernel caches

Every request is a round trip to user space, so firnfs lets the kernel answer what it can, and corrects it only where it would otherwise be wrong.

### Where a caller wakes

Over io_uring each core has a queue and four server threads pinned to it, so a request is answered on the core it came from. Each thread has a ring of its own and holds one request at a time. The kernel gives a request to a thread that is waiting for one, so a thread asleep in a flush holds up nobody: with one thread per queue, every request from a core waited for the `fsync` in progress there, whichever tenant it belonged to. Whether the caller then wakes on that core is the scheduler's choice. It sees the core busy with the thread that is writing the reply, and prefers an idle core, which costs an interrupt between cores per request.

So a queue thread runs in the idle scheduling class. A core that runs only idle-class threads counts as idle, the caller is woken on it, and the caller preempts the thread at once. An idle-class thread gets almost nothing while any other task wants its core, so a watchdog reads each serving thread's scheduler statistics every 25 ms. A thread that spent four fifths of a period waiting for its core, or was runnable for a whole period and never ran, goes to the normal class at nice -10, where a caller from the root control group still tends to wake in place. It stays there 200 ms, then yields again; each failure in a row doubles the stay, up to 64 s, and a second of yielding without starving resets it. A thread that has served nothing for a second goes to the normal class too, until its next request: nobody would see it starve. A request that carries 64 KiB or more, or asks to read as much, is served in the normal class and the thread yields again before it replies: over that much work the thread could be kept off its core for a long time, and the caller still wakes in place. Leaving the idle class needs `CAP_SYS_NICE`, so a server without it never enters it. [performance.md](performance.md#the-round-trip) has the measurements.

### Names and attributes

Inside a volume the kernel is the only writer, so a name or an attribute it holds stays true, and it may keep them for an hour. Two things change behind it: a fork or a drop changes the top directory, and a file's first change in a fork changes which inode its names lead to. For those the server tells the kernel what to drop.

There are two kinds of message, and the kernel may make the sender of either wait. One drops a name. It takes the directory's lock, which a request the server has not answered yet may hold. The other makes the kernel ask for an inode's attributes again. It waits for an inode that is being evicted, and evicting a file can wait for a flush, which is a request. So a request handler sends neither for a file: both go from a thread of their own and arrive a moment later. A directory is the exception. Evicting one waits for no request, so the server sends a directory's attribute message itself, before the reply and outside its lock, and the caller's next call already asks.

A drop uses the second kind on the volume's root. A later walk through the name checks the root's permissions first, is told the volume is gone, and looks the name up again. So volume names are cached like any other, and a dropped one stops resolving when the drop returns.

### Listings

The server answers the first `opendir` with `ENOSYS`. The kernel then sends neither it nor `releasedir`, keeps each listing in the directory's cached pages, and at the start of a listing compares the directory's change count and mtime with the ones it cached. Changes inside a volume go through the kernel and move the count. The top directory's mtime moves at every fork and drop, and the kernel is made to ask for it.

A listing answers what a lookup of each entry would (`READDIRPLUS`) when the kernel expects lookups to follow, so a walk that looks at every entry costs a request per listing, not per entry. Each such entry holds one kernel reference, as a lookup does.

### Writes and times

The kernel's writeback cache is on: a `write` returns once the kernel has the page, and pages reach the server in batches. The kernel then owns a regular file's size and times and sends the times in requests of their own. A write keeps the times the store has, whichever way it comes, so the store ends with the kernel's.

A write from the cache can be refused, most often for lack of space, and by then the caller is gone. The kernel keeps the error for `fsync` and `close`. A program that calls neither would write for ever: `dd` onto a full 256 MiB filesystem reached 1 TB. So after a refusal the server has the kernel drop what it knows of the file's attributes. The kernel then asks for them before the next `write` to the file, with the descriptor the write came on, and is given the error in place of an answer. NFS reports late errors at the next write too. A read or a `stat` of the file is told nothing, and neither is a write once there is more room.

After an unlink, a rename or a link the kernel stamps the file and sends the stamp. When a fork still shares the file with its sealed parent, the stamp arrives for the shared inode. The operation has already stamped the fork's copy, so the server answers and stores nothing. By then the kernel has also taken a link off the shared inode, which every fork sees, so the server has it ask for the attributes again, a moment later.

### What this rests on

The kernel behaviour above was read in the Linux 6.18 source (`fs/fuse/dir.c`, `readdir.c`, `inode.c`, `file.c`). Most of it is not a documented interface. The mount tests check each consequence: listings after changes, forks and drops, link counts in other forks after an unlink, and a dropped volume's name. CI runs them on its kernel.

## Layers as streams

Unpacking an image layer through a mount costs about eleven requests per file: the kernel looks the name up, creates the file, asks for its capabilities, writes it, sends its times, and sends owner, mode and times again as the unpacker sets them. A layer of 5,600 entries is 60,000 round trips, and no server can make the kernel send fewer.

So a volume also takes a layer as one stream. The top directory has a name `<volume>.tar` for every volume. It is not listed, and it is a write-only file of the server's user. A tar written to it, uncompressed and from offset 0 in order, is applied to the volume by the server: each entry becomes the same edits a request would have made, through the same verified store. The requests are then one per megabyte of layer.

The stream is read as containerd reads a layer. `.wh.<name>` removes a name from the layers below and `.wh..wh..opq` hides everything below in its directory. A directory over a directory merges and anything else replaces what was there. Missing parent directories are made. A path is walked inside the volume: a symlink in it is followed from the volume's root, and `..` cannot leave. Directory times are set last. `ustar`, pax and GNU long names are read, and extended attributes from pax records are stored.

Applying a stream changes a volume without the kernel hearing of it, which breaks the rule the caches rest on. Three things restore it. A stream may start only while the kernel holds nothing in the volume but its root. Until the stream ends, every other request on the volume fails with `EBUSY`, which the kernel does not cache, so it learns nothing meanwhile. When the stream ends, the server has the kernel drop each name the stream changed in the root, and the attributes of the root and of any node a request that raced with the start got hold of.

The writer opens the file with `O_DIRECT`, because cached pages reach the server in any order and a stream has one. `fsync` ends the stream: it fails unless the tar ended between entries, and the volume answers requests again either way. The kernel sends no request at `close` on this mount, so a writer that dies leaves the volume busy until it is dropped or a new stream starts at offset 0. A stream that fails leaves what it had applied.

A hard link entry is a second name for what its target path names, a symlink included, as containerd has it. Attributes in the `user.` space are kept on files and directories only, which is the kernel's rule.

Two things differ from containerd's applier. A hard link entry leaves the file's owner, mode and times alone. POSIX ACL attributes are skipped, as a mount refuses to store them.

`snapshotter/layers_test.go` unpacks four images both ways, as streams and by containerd's own unpacker through the mount, and compares every entry: type, mode, owner, modification time, link count, link target, device number, content digest and extended attributes. Alpine, UBI 9 init with its 11,165 entries, `python:3.13-slim` and `postgres:17` come out the same. CI runs it.

The gain is in [performance.md](performance.md#containers).

## Another server under a mount

`firnfs upgrade` puts another program in the place of the server. The mount stays. Programs on it keep their descriptors, maps, locks and files without a name, and their calls wait meanwhile: 25 ms with few files, 0.33 s with 300,000, which is the time to recover them from the image.

The server does this to itself with `exec`. The process stays, with its number and the descriptors it wants to keep, and nothing else of the old program does.

1. Each thread that serves ends the request it has and takes no other. Requests wait in the kernel.
2. Everything is committed, as at an unmount.
3. What the image does not say goes into a memory file: the numbers the kernel knows files by, with its count of lookups for each, the key of the name hash, so that listings go on where they were, the next free inode and volume numbers, and invalidations not sent yet.
4. The new program starts in the same process, recovers the image, takes over the rest, and serves.

Before step 1 the server runs the program that is to follow and asks whether it knows the format of step 3. A program that does not, or is not there, changes nothing. If a volume is taking a tar stream the upgrade is refused, because the stream is known to one process only.

Over io_uring step 1 takes more. A server thread offers the kernel a place for a request and waits. When a thread goes, a request that arrives in its place just then fails with `ECANCELED`. A small test server under load, killed again and again, did that to a caller at the 34th time; the code is `fuse_uring_send_in_task` in Linux 6.18.44. So no place may be free when the threads go. A child of the server makes one request for each place, from each CPU. They fill the places that are free and wait there like requests of anybody else. The kernel writes requests to the addresses it was given, so the places are in shared memory at a fixed address, where the next program maps them again. It answers what it finds in them first.

A bug that panics while a request is served costs that request, which fails with `EIO`. The server then upgrades itself to the program at its path, at most once a minute, so that what it counts beside the store is counted anew. A panic inside the core ends the server instead, because a change may be half made there.

A server that is killed takes the mount with it. Up to 50 ms of changes that programs were told of are only in its memory, and so are the requests it was serving.

## Set-id files

A set-uid file lends its owner's identity to whoever runs it. That is the owner's statement about those bytes, so it must not outlive a change to them that the owner did not make.

On a filesystem in the kernel there is one copy of the mode. A write by an unprivileged caller clears the set-id bits in that copy before the data lands, and exec reads the same copy.

Under FUSE there are two copies: the server's, and the inode the kernel caches. exec reads the kernel's. If the server cleared the bits during a write, the kernel would not hear of it: a write's reply carries no attributes. The kernel would go on running the changed bytes with the old bits until its copy expired.

So firnfs never changes a mode in a write. The rules, all in `model/privilege.rs`:

- Only a `SETATTR` changes mode, owner or group, and its reply tells the kernel the result. The kernel's copy is therefore never stale, and firnfs can let it live for an hour.
- A write or truncation by a caller who lacks `CAP_FSETID` to a file with set-id bits is refused with `ETXTBSY`. The kernel marks such requests. A caller with the capability writes as usual and the bits stay, as on any Linux filesystem.
- A change of owner or group clears the bits in the same operation.
- A file is created without set-id bits, whatever mode was asked for. It has no bytes yet to vouch for. Tools set the mode after writing the content, so they lose nothing: `tar`, `cp -a`, `install` and Python's `shutil.copy2` were checked here, as root and as an ordinary user.
- Capabilities need no rule here. The kernel reads them from the server at each exec and removes them itself before a write.

This costs one test of the mode on a marked write, and no extra requests. POSIX allows it: the standard says a write may clear the bits, not that it does, and an implementation may refuse with an error of its own. It is not what ext4 does, which writes and drops the bits, so a program that relies on that is surprised here.

A setgid directory passes its group to what is created in it, and the bit to directories created in it.

## Directories

A directory has to answer three things: a lookup by name, a listing that can stop and resume at a 64-bit offset while the directory changes, and both at a cost a hostile tenant cannot raise for everyone else. The last matters here more than on a kernel filesystem, because one server and one lock serve every container.

The table is a tree over the hashes of the names (`tree/names.rs`). A leaf holds up to 32 names in the order of their hashes, and a branch has sixteen children, one for each value of the next four bits. A lookup hashes the name, walks down and compares within one leaf. Leaves and branches are shared pointers like the block map's, so a fork shares the table of a directory and its first change copies one path, whatever the size of the directory.

A listing walks the tree in order, and the offset it hands the kernel is the hash it stopped after, so a name that stays in the directory is listed once however much is added or removed around it. Nothing is kept per open directory. ext4 lists its indexed directories in hash order and uses the hash as the offset for the same reason, and ZFS does the same with part of the hash and a number that tells colliding names apart.

The hash is SipHash under a key drawn when the server starts. With a fixed public hash such as the FNV-1a used before, names that collide can be made in bulk, which is an inference from how such hashes are built and was not tried here; a container could then fill one leaf and make every lookup in that directory a scan, with the lock held. ext4 seeds its directory hash per filesystem and ZFS salts each directory for this reason. The key is not stored: the table is rebuilt from the log at each mount, so the order of a listing differs from mount to mount.

Two alternatives were weighed. A map ordered by name has no collisions to defend, and it has no 64-bit position that survives a change, so listings would need a copy per open directory or a second index by insertion number, as btrfs keeps. The standard library's hash map has no order to resume in. Both would also need an assumption about byte strings that the verifier's library does not prove, where the present table needs only that the hash is a function.

Names with the same hash share an offset and go to the kernel in one reply. If a program's buffer ends between two of them the second is skipped. For that two names in one directory must share 63 bits of a keyed hash, which for a million names happens in about one directory in twenty million.

## Reading

A read is two steps. The first finds where the bytes are: a list of pieces, each a run of device bytes or a run of zeros. It runs under the lock, shared, and does not touch the device. The second reads the pieces from the device and runs with the lock released, so a change does not wait for a reader's device read.

What makes the second step safe is that a block a file names is never written again until a checkpoint frees it, and that is a theorem ([proof.md](proof.md#a-read-in-two-steps)). Writes go to free blocks, and commits write the log and the head. So the located pieces hold the same bytes whatever runs in between, except a checkpoint. A reader keeps checkpoints out with a second lock that it takes, shared, before it releases the first and holds until its device read returns. A checkpoint takes that lock alone, so it waits for the device reads in flight and for nothing else. A read that located its bytes before an overwrite returns the bytes from before it, which is the order the lock gave the two.

A read asks the device once for each run of blocks that follow one another on it, and fills a hole with zeros in one step. Writes place a run of blocks at a time, so a file written in order reads in few requests. Measured on a cached image file this did not change the rate for stored data, 2.9 to 5.4 GiB/s before and 3.9 to 4.8 after, which is within the noise: the copies dominate there. It raised reading a hole from 1.3 to about 50 GiB/s. A read still copies twice, once from the device and once into the reply.

## Hardware assumed

Three kinds of device, by what a durable write costs. The figures are from published measurements and vendor data, not ours, except the last row.

| Device | Write, one at a time | Flush | What limits a commit |
| --- | --- | --- | --- |
| Local NVMe with power-loss protection | about 10 µs | about free: an acknowledged write is durable | CPU per request |
| Local NVMe without it | about 10 µs | 0.5 to 3 ms | the number of flushes |
| Network volume | 40 µs to 2 ms | free or absent | round trips that wait for each other, and the number of requests |
| The VM used for [the measurements](performance.md) | 39 µs | none is sent | the same as a network volume |

Other figures the design relies on:

- A PCIe 5.0 drive takes 6 to 10 GB/s of sequential writes, which is more than one core hashes, so hashing has to spread over cores.
- A read costs several times a write on a local drive, so the write path should not read.
- Requests of 128 KiB and more make the per-request CPU cost vanish.
- Network volumes charge and throttle per request.

One rule serves all three kinds: a commit is one wave of writes that do not wait for each other, then at most one flush. The digests in the head are what allow that, since no write has to land before another. Where hashing would cost more than a second wave, the commit takes the second wave.

## The model

The proofs are stated against this model. It lives in `crates/firn-core/src/model`.

```
Meta   = { mode, rdev, uid, gid, mtime, ctime, atime }
Entry  = { dir: Ino, name }
Node   = { meta, links: Set<Entry>, body: File(bytes) | Dir(name -> Ino), xattrs: name -> bytes, owner: Vol }
Tree   = Ino -> Node
Volume = { tree, sealed, parent: Vol }
Space  = Vol -> Volume
```

Well-formedness makes entries and links inverse: every entry names an existing node that lists the entry among its links, and every link is backed by its entry. A file may have many names. A directory has one at most.

Edits change one tree: `Create`, `Unlink`, `Rename`, `Link`, `Write`, `Truncate`, `Punch`, `Reserve`, `SetMeta`, `SetXattr`, `Reap`. `Unlink` removes a name. A node left with none is an orphan, and `Reap` removes it. The shell reaps once the kernel drops its last reference, so an unlinked file stays usable while it is open. Every node an edit touches becomes the editing volume's.

Every edit carries its time. A node's `ctime` is the time of the last edit that touched it. Its `mtime` is the time its content last changed: a file's bytes, or a directory's names. Its `atime` changes only when it is set.

Operations change the space: an edit in a volume that is not sealed, `Fork`, `Seal`, `Drop`. A fork's number has to be above its parent's, so every line of descent runs down to volume 0. `Drop` refuses a volume that still has forks, so an inherited node always has its owner to be read from.

`Write` starts on a block edge and ends on one or at the end of the file, so that a stored file is a list of blocks and a write never needs the data it replaces. `Truncate` cuts at any byte: each block entry has its own length, and bytes past it read as zero. `Punch` makes a range zero, from any byte to a block edge. `Reserve` makes a file as long as the range and changes no byte it has; that the range has room is not in the model.

`Rename` refuses to move a directory into itself or anything below it, and leaves two names of one file alone.

The store keeps three histories: `durable`, `flushing` and `pending`. The state is always `replay(durable + flushing + pending)`. A commit moves `pending` to `flushing` when it writes the log and the head, and `flushing` to `durable` once the flush is done. `checkpoint` first finishes any batch in flight, then replaces everything with one durable history that replays to the same state. A crash drops `pending`, and keeps `flushing` whole or not at all. A stored operation names an extent where the model operation has bytes, and it is resolved against the device before it is replayed.

## Source layout

```
crates/firn-core    verified library
  model/            specification: trees, edits, volumes, replay, laws
  tree/             in-memory trees, the node trie, volumes, proved against the model
  stored.rs         operations as logged, and how they resolve to model operations
  wire/             byte formats and round-trip proofs
  hash.rs           BLAKE3 and the assumption made of it
  digest.rs         hash for the directory table
  disk/             device model (trusted), files and block devices (trusted), block checksums
  store/            layout, block allocator, commit, checkpoint, second copy, recovery
crates/firn-fuse    unverified transport: the FUSE protocol over /dev/fuse and io_uring
crates/firnfs       unverified shell: CLI, lock, kernel ids, request handlers, upgrades
snapshotter         unverified containerd snapshotter, in Go
release             the build of the two programs in containers, and their image
suites              other people's tests, and long runs, against the mount
bench               measurements beside ext4
```
