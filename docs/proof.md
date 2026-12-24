# Proofs

`firn-core` is written in Rust with [Verus](https://github.com/verus-lang/verus). A Verus function carries its contract next to its body: what it requires and what it ensures. Verus checks at build time that the body meets the contract for every input, using the Z3 solver. A contract that does not hold is a build error.

```console
$ cargo verus verify -p firn-core
verification results:: 657 verified, 0 errors
```

The crate contains no `assume` and no `admit`. What it does take on trust is listed under [Assumptions](#assumptions).

## The guarantee

After a crash, the filesystem recovers to a state it actually passed through. Recent work may be lost. The surviving state is never a mix of old and new operations that did not exist at any one time. This holds across volumes: all of them recover to the same moment.

In terms of the model: the durable state is always a prefix of the operation history, cut at a commit. A crash during a commit keeps all of its batch or none.

A sealed volume never changes. A file that a fork inherited and has not changed is, byte for byte, the file its owner has.

## What is proved

### Trees and volumes

- Every edit keeps a tree well-formed: no dangling name, no stale link, and at most one name for a directory (`model/laws.rs`).
- No edit closes a loop of parent links. A ranking exists in which every linked directory sits one above its parent, and each edit keeps one (`model/acyclic.rs`). Removing the ancestor check from `rename` makes this proof fail.
- Every set of volumes a history can build is sound (`model/lineage.rs`): each tree is well-formed, each volume but the first was forked from a sealed one, and a sealed volume stays as it is for as long as it exists.
- An inherited file is its owner's file. Each node records its owner, the volume that last changed it, and a fork inherits nodes with their owners. A node equals the node its owner has at that inode, and an owner other than the volume itself is sealed (`owner_has_it`). So two volumes that hold a file with the same owner hold the same file, and nothing can change it. The mount relies on this to let forks share cached pages.

### Set-id files

A set-uid or set-gid file runs with its owner's or its group's identity, so its bytes and its bits have to change together or not at all (`model/privilege.rs`).

- Only `SetMeta` changes a node's mode, owner or group. No write, truncate, link or rename does (`only_set_meta_resets`).
- Only `Write`, `Truncate`, `Punch` and `Reserve` change a file's bytes (`only_writes_rewrite`).
- A new owner or group leaves a file without set-id bits (`new_owner_is_plain`), and a new file starts without them whatever mode it was created with (`born_plain`).
- `Store::pwrite`, `truncate`, `punch` and `reserve` refuse a caller who may not keep set-id bits when the file has them, and change nothing (`set_id_bytes_are_kept`, and the contracts of the four).

Together: the bytes under a set-id bit change only at the hands of a caller the kernel trusts to keep it, and the mode the kernel was last told is the mode the file has.

### The code against the model

- The in-memory volumes do what the model prescribes for every operation: the same new state on success, the same error and an unchanged state on failure (`tree/fs.rs`, `tree/volumes.rs`).
- File contents are part of that. A file is a map from blocks to device extents, and its bytes are defined by reading those extents from the device (`tree/file.rs`).
- `lookup` and `read` return what the model says (`model/query.rs`, `tree/fs.rs`, `store/store.rs`). A read is two steps, described next.
- A write at any offset does what `pwrite` does (`model/posix.rs`, `store/posix.rs`). The tree only replaces whole blocks, so the store widens a write to the block edges with the bytes already there, and the proof says the widened write is the one that was asked for.
- A truncation at any length is one operation of the model. It shortens the entry of the block it ends in and moves no data (`File::resize`). Punching a hole is the same in the middle of a file, up to a block edge (`File::punch`), and allocating a range adds zeros past the end and nothing else (`File::reserve`).
- A store operation that returns an error has changed nothing (the contracts of `mutate`, `pwrite`, `truncate`, `punch` and `reserve`). A write checks that it applies, puts its data in free blocks that nothing names yet, and only then records it. However many runs the data landed in, it is one record, and a record is applied whole or not at all, so a write cannot stop half way.
- That holds for an error of the device too. After a write or a flush it refused, no change is taken any more, and `lookup`, `size` and `read` go on to return what the model says of the state before (`Store::legible`). Of a commit or a checkpoint that fails half way, no file shows anything.

### A read in two steps

- `locate` finds where a read's bytes are and does not touch the device. It returns pieces, each a run of device bytes or a run of zeros. Read from the device and laid end to end, the pieces are what the model says the read returns (`File::locate`, `Store::locate`, `disk/piece.rs`).
- `fetch` reads the pieces, one device read each, and returns those bytes (`disk/piece.rs`). `Store::read` is `locate` then `fetch`.
- Every device byte a piece names is a byte some file names. Such a byte stays named and keeps its value through every store operation but one: `mutate`, `pwrite`, `truncate`, `punch`, `reserve`, `seal`, `settle`, `drain`, `commit`, `twin`, `rest`, `park` and `advance` each ensure it (`Store::keeps`).
- The one is adopting a checkpoint, which frees blocks. It leaves every byte that was named as it was, named still or not (`Store::leaves`, ensured by `checkpoint` and `adopt`).
- So pieces located in one state fetch the same bytes in any state reached from it by those operations, a checkpoint included (`Store::located_stays`). Only a write after a checkpoint can take a freed block. The mount relies on this to fetch without the lock, and keeps checkpoints out while it does, see [Reading](design.md#reading).

### Crashes

- A data write never changes the durable volumes or the current ones. It only touches blocks the allocator had free, and no file refers to a free block (`store/marks.rs`, `store/image.rs`).
- Commit is atomic under crashes, and operations may run while it flushes. A commit goes in two steps, `seal` in `store/store.rs` and `settle` in `store/commit.rs`, and the store is free between them. Every device write, by the commit or by an operation running beside it, carries a proof that each state a crash could leave recovers to the durable history, alone or with the whole batch in flight.
- Checkpoint is atomic under crashes and keeps every volume. Each state a crash could leave recovers to the old history or to a history whose replay is the current state (`Store::checkpoint_within`).
- The same holds for a checkpoint built beside the store while it runs (`store/draft.rs`). The store hands out its volumes and notes what changes from then on. The new log is encoded away from the store, laid into the unused half in pieces (`park`), brought up to date (`advance`, `Behind::catch_up`) and taken over (`adopt`). What ties a draft to its store is a shared pointer to the state it started from: the same allocation has the same past, so the proof needs nothing else about what happened in between. A draft that belongs to another past is refused.
- Recovery returns the history of the newest head the device bears out: the log has the digest the head names, and so does the data that head vouches for. Data a head does not vouch for was durable before the head was written. After any crash that is the durable history, alone or with the whole batch in flight. The volumes recovery builds are the replay of that history (`store/recover.rs`).
- Decoding a log inverts encoding it (`wire/`).

### Data structures

- The nodes of a tree are a persistent 64-way trie that grows a level when an inode number needs it, proved against a plain map (`tree/nodes.rs`). A fork shares the whole trie and a change copies one path, so a fork copies no node.
- A file's block map is a tree of shared pointers without its holes, proved against a plain sequence (`tree/blocks.rs`). A copy shares the root and a change copies one path. The two walks that the checkpoint planner and the accounting use are tested against an ordered map, not proved.
- A directory is a tree over the hashes of its names, proved against a plain map (`tree/names.rs`) for any hash that is a function of the name. The walk that lists it is tested against an ordered map, not proved.
- The check a checkpoint runs, that the new log rebuilds the current state, compares a fork with its parent and skips what the two share (`levels_alike_since`). The skipping is proved sound, so the check takes time in what volumes changed.

## Assumptions

- Verus, Z3, and rustc are correct.
- The model in `model/` says what a filesystem should do. It is the definition of correct, so it has to be read. It follows POSIX where POSIX speaks; [limits.md](limits.md#limits-against-posix) lists where the mounted filesystem does not.
- The device behaves as `disk/mod.rs` says:
  - An unflushed write to the body may leave any bytes in its range, and leaves the bytes around it alone. Devices write whole sectors, so this asks that a sector torn by a power cut keeps what the write did not change in it. SQLite calls this [powersafe overwrite](https://www.sqlite.org/psow.html) and relies on it too. The log needs it, because a commit goes on in the block where the last one ended.
  - A write followed by zeros to the end of its block (`write_padded`) is one write of the data and the zeros.
  - A flush makes durable everything written before it began. Bytes written while it runs are not covered by it.
  - An unflushed write to a head slot leaves the old head, the new one, or bytes whose trailing digest does not match them.
  - A disk's flush reports success only when the flush is done. The store takes that report only through a ticket that names the store and the flush it was cut for.
  - A read returns what was written. Bad media are outside the model, see [Damage](#damage).
  - A write that fails may leave any bytes in its range and leaves the others alone. A flush that fails changes nothing that is read. `disk/stage.rs` keeps what the device refused in memory for readers. After a failed flush the kernel may in time give back an old block for one it had taken, which is damage and is found by its checksum.
- `disk/file.rs` implements that model over a file or a block device, and `disk/stage.rs` gathers writes that touch into one. Neither has a proof. A second handle on the same file (`Reader`) reads the bytes the first handle wrote.
- Five small functions have a contract the verifier does not check: `edit`, `own` and `shared` on `Arc` (`arc.rs`), `blank` and `put` on byte slices (`disk/piece.rs`). Each is a line or two. Others are declared to the verifier without a contract, such as the sums and the planner, and nothing can rest on what they return.
- BLAKE3, in two ways (`hash.rs`). The `blake3` crate computes it, with no proof. And the proof assumes that two different inputs never have the same digest. That is false as mathematics and is the standard cryptographic assumption: nobody can find such a pair.
- The hash of a name (`digest.rs`) is the standard library's SipHash under a random key. The proof assumes only that equal names hash alike while the process runs.
- The specifications `vstd` assumes of the Rust standard library.
- The kernel's handling of set-id files, read from its source and tested in `crates/firnfs/tests/mount.rs`:
  - exec reads a file's mode from the kernel's cached inode, after it has shut writers out, and reads capabilities from the server each time.
  - A write or a truncation carries a flag when its caller lacks `CAP_FSETID`.
  - The kernel takes a file's attributes from the reply to `SETATTR`, which is the only request that changes mode or owner.
  - The kernel removes a file's capabilities itself before a write, a truncation or a change of owner.
- The kernel retries by path after `ESTALE`. The first write through a fork depends on it. See [Sharing between forks](design.md#sharing-between-forks).

## Damage

The model has no bit rot, so what firnfs does about it is tested and not proved. It is built so that a mistake there cannot reach the proved part.

- Every data block has a CRC-32C, in the log beside the block's address. It is checked on every read from the device, and a mismatch is an error. The proofs carry the sums along and use them for nothing.
- The committed log is copied into the half not in use (`Store::twin`). The copy has a contract that it changes nothing: the state, the history and every named byte stay.
- `heal` runs before recovery when recovery fails. It puts damaged pieces of the log back from the copy and has no proof. It writes only what the digest in a head vouches for, and recovery, which is proved, then judges the result as it judges any device.

## Not covered

Code with no proof:

- `crates/firn-fuse`, which speaks the FUSE protocol to the kernel, and stops for an upgrade.
- `crates/firnfs`, the shell: the FUSE request handlers, the lock, the thread that commits and the one that builds checkpoints, the numbers it gives new inodes and volumes, the count of free and promised blocks, the table of what the kernel's ids stand for, and the translation of nodes into attributes and directory listings.
- `snapshotter/`, a thin Go program.
- The checkpoint planner (`tree/plan.rs`). It does not need one: the store replays its output and compares the result with the real volumes, so a wrong plan fails the checkpoint and changes nothing.
- `store/heal.rs`, see [Damage](#damage).

Properties with no proof:

- Linearizability. One reader-writer lock orders everything: changes run alone, reads share. The lock and that split are trusted.
- That a read fetches before a write takes a block it located. The mount holds a second lock, shared, from before it releases the first until the fetch returns, and a checkpoint takes the second lock alone (`Engine::read` in `crates/firnfs/src/engine.rs`, `engine/compact.rs`). The theorems above cover everything else that can run in between. This was checked once by hand and is not a test in the repository: a build that holds one read for 3 s between the two steps, while the file is rewritten and the device filled twice, returned the file's own bytes with the second lock and none of them without it.
- Progress and timing. The model lets any mutation fail with `ENOSPC`.
- That the mount shares a file between forks only when the core says it may. The theorem is proved. The code that keys the kernel's inodes by owner is in the shell.
- That the shell passes the kernel's flag on unchanged, and replies to `SETATTR` with the attributes the core now holds. Both are a line each in `crates/firnfs/src/fuse.rs`.
- That a write into an allocated range finds a free block. The count behind it is the shell's.

## What the tests are for

The proofs end at the device model on one side and at the store's interface on the other. The tests work on what lies beyond.

- The crash model (`crates/firn-core/tests/crash.rs`) runs the store on a simulated device that stops at a random call and tears what was not flushed, and compares what recovery returns with a plain map.
- `crates/firnfs/tests/power.rs` does the same to the whole server through a device that is itself a FUSE file: it loses power at a random write, with unflushed sectors kept, lost or torn. With the flush made a no-op both tests fail at once.
- `damage.rs` flips bytes under a mount and beside one, `full.rs` fills the device and the log, `server.rs` stops the server, `upgrade.rs` puts another in its place under programs that must not notice.
- `mount.rs` compares the mount with a plain directory under random operations, and checks what the shell assumes of the kernel.
- `suites/` runs other people's tests and programs: see [limits.md](limits.md#test-suites).
