# Proofs

`firn-core` is written in Rust with [Verus](https://github.com/verus-lang/verus). A Verus function carries its contract next to its body: what it requires and what it ensures. Verus checks at build time that the body meets the contract for every input, using the Z3 solver. A contract that does not hold is a build error.

```console
$ cargo verus verify -p firn-core
verification results:: 476 verified, 0 errors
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
- Only `Write` and `Truncate` change a file's bytes (`only_writes_rewrite`).
- A new owner or group leaves a file without set-id bits (`new_owner_is_plain`), and a new file starts without them whatever mode it was created with (`born_plain`).
- `Store::pwrite` and `Store::truncate` refuse a caller who may not keep set-id bits when the file has them, and change nothing (`set_id_bytes_are_kept`, and the two functions' contracts).

Together: the bytes under a set-id bit change only at the hands of a caller the kernel trusts to keep it, and the mode the kernel was last told is the mode the file has.

### The code against the model

- The in-memory volumes do what the model prescribes for every operation: the same new state on success, the same error and an unchanged state on failure (`tree/fs.rs`, `tree/volumes.rs`).
- File contents are part of that. A file is a map from blocks to device extents, and its bytes are defined by reading those extents from the device (`tree/file.rs`).
- `lookup` and `read` return what the model says (`model/query.rs`, `tree/fs.rs`, `store/store.rs`). A read is two steps, described next.
- A write at any offset does what `pwrite` does (`model/posix.rs`, `store/posix.rs`). The tree only replaces whole blocks, so the store widens a write to the block edges with the bytes already there, and the proof says the widened write is the one that was asked for.
- A truncation at any length is one operation of the model. It shortens the entry of the block it ends in and moves no data (`File::resize`).
- A store operation that returns an error has changed nothing, unless the device itself failed (the contracts of `mutate`, `pwrite` and `truncate`). A write checks that it applies, puts its data in free blocks that nothing names yet, and only then records it. However many runs the data landed in, it is one record, and a record is applied whole or not at all, so a write cannot stop half way.

### A read in two steps

- `locate` finds where a read's bytes are and does not touch the device. It returns pieces, each a run of device bytes or a run of zeros. Read from the device and laid end to end, the pieces are what the model says the read returns (`File::locate`, `Store::locate`, `disk/piece.rs`).
- `fetch` reads the pieces, one device read each, and returns those bytes (`disk/piece.rs`). `Store::read` is `locate` then `fetch`.
- Every device byte a piece names is a byte some file names. Such a byte stays named and keeps its value through every store operation except a checkpoint: `mutate`, `pwrite`, `truncate`, `seal`, `settle`, `drain` and `commit` each ensure it (`Store::keeps`).
- So pieces located in one state fetch the same bytes in any state reached from it by those operations (`Store::located_stays`). The mount relies on this to fetch without the lock, see [Reading](design.md#reading).

The theorem stops at a checkpoint, which is the one operation that frees blocks. That a checkpoint changes no data block and only forgets some is how the code is written and is not stated as a contract.

### Crashes

- A data write never changes the durable volumes or the current ones. It only touches blocks the allocator had free, and no file refers to a free block (`store/marks.rs`, `store/image.rs`).
- Commit is atomic under crashes, and operations may run while it flushes. A commit goes in two steps, `seal` in `store/store.rs` and `settle` in `store/commit.rs`, and the store is free between them. Every device write, by the commit or by an operation running beside it, carries a proof that each state a crash could leave recovers to the durable history, alone or with the whole batch in flight.
- Checkpoint is atomic under crashes and keeps every volume. Each state a crash could leave recovers to the old history or to a history whose replay is the current state (`Store::checkpoint_within`).
- Recovery returns the history of the newest head the device bears out: the log has the digest the head names, and so does the data that head vouches for. Data a head does not vouch for was durable before the head was written. After any crash that is the durable history, alone or with the whole batch in flight. The volumes recovery builds are the replay of that history (`store/recover.rs`).
- Decoding a log inverts encoding it (`wire/`).

### Data structures

- The nodes of a tree are a persistent 64-way trie that grows a level when an inode number needs it, proved against a plain map (`tree/nodes.rs`). A fork shares the whole trie and a change copies one path, so a fork copies no node.
- A file's block map is a vector in chunks behind shared pointers, proved against a plain sequence (`tree/blocks.rs`). A copy shares every chunk and a change copies one.
- The directory map is a hash table proved against a plain map (`tree/names.rs`), for any hash that is a function of the name.
- The check a checkpoint runs, that the new log rebuilds the current state, compares a fork with its parent and skips what the two share (`levels_alike_since`). The skipping is proved sound, so the check takes time in what volumes changed.

## Assumptions

- Verus, Z3, and rustc are correct.
- The model in `model/` says what a filesystem should do. It is the definition of correct, so it has to be read. It follows POSIX where POSIX speaks; [limits.md](limits.md#limits-against-posix) lists where the mounted filesystem does not. One of those is the model's own: it has no access time.
- The device behaves as `disk/mod.rs` says:
  - An unflushed write to the body may leave any bytes in its range.
  - A write followed by zeros to the end of its block (`write_padded`) is one write of the data and the zeros.
  - A flush makes durable everything written before it began. Bytes written while it runs are not covered by it.
  - An unflushed write to a head slot leaves the old head, the new one, or bytes whose trailing digest does not match them.
  - A disk's flush reports success only when the flush is done. The store takes that report only through a ticket that names the store and the flush it was cut for.
- `disk/file.rs` implements that model over a file. It has no proof. A second handle on the same file (`Reader`) reads the bytes the first handle wrote.
- BLAKE3, in two ways (`hash.rs`). The `blake3` crate computes it, with no proof. And the proof assumes that two different inputs never have the same digest. That is false as mathematics and is the standard cryptographic assumption: nobody can find such a pair.
- The hash of a name (`digest.rs`) is the standard library's SipHash under a random key. The proof assumes only that equal names hash alike while the process runs.
- The specifications `vstd` assumes of the Rust standard library, and three of our own for `Arc` (`tree/arc.rs`): a value reached through a shared pointer is the value put there, whether it is borrowed in place, copied out, or found to be the same allocation.
- The kernel's handling of set-id files, read from its source and tested in `crates/firnfs/tests/mount.rs`:
  - exec reads a file's mode from the kernel's cached inode, after it has shut writers out, and reads capabilities from the server each time.
  - A write or a truncation carries a flag when its caller lacks `CAP_FSETID`.
  - The kernel takes a file's attributes from the reply to `SETATTR`, which is the only request that changes mode or owner.
  - The kernel removes a file's capabilities itself before a write, a truncation or a change of owner.
- The kernel retries by path after `ESTALE`. The first write through a fork depends on it. See [Sharing between forks](design.md#sharing-between-forks).

## Not covered

Code with no proof:

- `crates/firn-fuse`, which speaks the FUSE protocol to the kernel.
- `crates/firnfs`, the shell: the FUSE request handlers, the lock, the numbers it gives new inodes and volumes, the table of what the kernel's ids stand for, and the translation of nodes into attributes and directory listings.
- `snapshotter/`, a thin Go program.
- The checkpoint planner (`tree/plan.rs`). It does not need one: the store replays its output and compares the result with the real volumes, so a wrong plan fails the checkpoint and changes nothing.

Properties with no proof:

- Linearizability. One reader-writer lock orders everything: changes run alone, reads share. The lock and that split are trusted.
- That a read fetches before a checkpoint can free what it located. The mount holds a second lock, shared, from before it releases the first until the fetch returns, and a checkpoint takes the second lock alone (`Engine::read` and `State::compact` in `crates/firnfs/src/engine.rs`). The theorem above covers everything else that can run in between. This was checked once by hand and is not a test in the repository: a build that holds one read for 3 s between the two steps, while the file is rewritten and the device filled twice, returned the file's own bytes with the second lock and none of them without it.
- Progress and timing. The model lets any mutation fail with `ENOSPC`.
- That the mount shares a file between forks only when the core says it may. The theorem is proved. The code that keys the kernel's inodes by owner is in the shell.
- That the shell passes the kernel's flag on unchanged, and replies to `SETATTR` with the attributes the core now holds. Both are a line each in `crates/firnfs/src/fuse.rs`.
- Detection of damage that is not a crash. The model has no bit rot. In practice the digests catch damage to a head, to the log, and to the hashed data of the newest commit. Damage to the newest commit looks like a crash that tore it, so recovery falls back to the commit before it. Damage to anything older in the log is reported. Data blocks of older commits are not checked.
