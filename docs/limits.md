# Limits

## Differences from POSIX

- A descriptor opened before a file's first change in its fork keeps reading the file the fork inherited, and a change through a read-only descriptor to such a file fails with `ESTALE`. See [Sharing between forks](design.md#sharing-between-forks). `--unshared` has neither.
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

## Other limits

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
- Through FUSE, metadata operations are several times slower than an in-kernel filesystem. See [performance.md](performance.md).
- Kernels that speak a FUSE protocol older than 7.36 are not supported.
