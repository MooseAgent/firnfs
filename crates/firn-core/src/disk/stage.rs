//! writes gathered in memory and made in large pieces, most of them by
//! a thread of their own. the model has them as written and not
//! flushed, which is what they are

use std::collections::VecDeque;
use std::fs::File;
use std::io;
use std::os::unix::fs::FileExt;
use std::sync::{Arc, Condvar, Mutex, MutexGuard};
use std::thread;

/// largest piece. host's cost per block stops falling here
const PIECE: usize = 256 << 10;

/// pieces waiting for the device before a writer has to wait too
const WAITING: usize = 32;

/// bytes from `at`, in file offsets
struct Chunk {
    at: u64,
    bytes: Vec<u8>,
    /// larger is newer
    serial: u64,
}

fn failed() -> io::Error {
    io::Error::other("an earlier write to the device failed")
}

impl Chunk {
    fn end(&self) -> u64 {
        self.at + self.bytes.len() as u64
    }

    fn touches(&self, at: u64, len: usize) -> bool {
        self.at < at + len as u64 && at < self.end()
    }

    /// what it has of the `out.len()` bytes from `at`
    fn overlay(&self, at: u64, out: &mut [u8]) {
        let (from, to) = (self.at.max(at), self.end().min(at + out.len() as u64));
        if from < to {
            let here = (from - self.at) as usize..(to - self.at) as usize;
            out[(from - at) as usize..(to - at) as usize].copy_from_slice(&self.bytes[here]);
        }
    }
}

#[derive(Default)]
struct Pieces {
    /// still growing at its end
    open: Option<Chunk>,
    /// closed, oldest first. no two chunks overlap: they leave in any order
    ready: VecDeque<Arc<Chunk>>,
    /// on their way to the device
    leaving: Vec<Arc<Chunk>>,
    /// of the newest chunk
    serial: u64,
    /// emptied buffers
    spare: Vec<Vec<u8>>,
    /// threads that wait for a piece to leave
    waiters: usize,
    /// refused by the device: every later write and flush fails, and
    /// reads find them here
    lost: Vec<Arc<Chunk>>,
    /// what the device said last when it failed something
    trouble: Option<i32>,
    closed: bool,
}

impl Pieces {
    fn close_open(&mut self) {
        self.ready.extend(self.open.take().map(Arc::new));
    }

    fn closed_ones(&self) -> impl Iterator<Item = &Arc<Chunk>> {
        self.ready.iter().chain(&self.leaving)
    }

    /// a few small ones are left to the flush, which writes them itself
    fn worth_a_thread(&self) -> bool {
        let large = |chunk: &Arc<Chunk>| chunk.bytes.len() >= PIECE / 2;
        self.ready.front().is_some_and(large) || self.ready.len() > WAITING / 8
    }

    fn intact(&self) -> io::Result<()> {
        match self.lost.is_empty() {
            true => Ok(()),
            false => Err(failed()),
        }
    }

    /// a chunk up to `serial` is still on its way
    fn owes(&self, serial: u64) -> bool {
        self.closed_ones().any(|chunk| chunk.serial <= serial)
    }
}

pub(super) struct Stage {
    file: File,
    pieces: Mutex<Pieces>,
    /// for the writer: a large piece is ready
    ready: Condvar,
    /// for `waiters`
    left: Condvar,
}

impl Stage {
    pub fn new(file: File) -> Arc<Stage> {
        Arc::new(Stage {
            file,
            pieces: Mutex::default(),
            ready: Condvar::new(),
            left: Condvar::new(),
        })
    }

    fn pieces(&self) -> MutexGuard<'_, Pieces> {
        self.pieces
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    /// until a piece another thread has taken is in the file
    fn wait<'a>(&self, mut pieces: MutexGuard<'a, Pieces>) -> MutexGuard<'a, Pieces> {
        pieces.waiters += 1;
        let mut pieces = (self.left.wait(pieces)).unwrap_or_else(|poisoned| poisoned.into_inner());
        pieces.waiters -= 1;
        pieces
    }

    /// `data`, then `pad` zeros
    pub fn write(&self, at: u64, data: &[u8], pad: usize) -> io::Result<()> {
        let len = data.len() + pad;
        let mut pieces = self.pieces();
        while pieces.closed_ones().any(|chunk| chunk.touches(at, len)) {
            pieces = self.write_one(pieces, u64::MAX);
        }
        pieces.intact()?;
        // a copy would buy nothing
        if len >= PIECE / 2 && pad == 0 {
            if (pieces.open.as_ref()).is_some_and(|open| open.touches(at, len)) {
                pieces.close_open();
                drop(pieces);
                self.empty()?;
            } else {
                drop(pieces);
            }
            return self.note(self.file.write_all_at(data, at));
        }
        let grows = (pieces.open.as_ref())
            .is_some_and(|open| open.end() == at && open.bytes.len() + len <= PIECE);
        if !grows {
            pieces.close_open();
            if pieces.worth_a_thread() {
                self.ready.notify_one();
            }
            while pieces.ready.len() > WAITING {
                pieces = self.write_one(pieces, u64::MAX);
            }
            pieces.serial += 1;
            let mut bytes = pieces.spare.pop().unwrap_or_default();
            bytes.reserve(PIECE.max(len));
            pieces.open = Some(Chunk {
                at,
                bytes,
                serial: pieces.serial,
            });
        }
        if let Some(open) = &mut pieces.open {
            open.bytes.extend_from_slice(data);
            open.bytes.resize(open.bytes.len() + pad, 0);
        }
        Ok(())
    }

    pub fn read(&self, at: u64, out: &mut [u8]) -> io::Result<()> {
        let len = out.len();
        // before the file: a piece that leaves meanwhile is there by then
        let staged: Vec<Arc<Chunk>> = {
            let pieces = self.pieces();
            let mut staged: Vec<_> = (pieces.closed_ones().chain(&pieces.lost))
                .filter(|chunk| chunk.touches(at, len))
                .cloned()
                .collect();
            if let Some(open) = pieces.open.as_ref().filter(|open| open.touches(at, len)) {
                if open.at <= at && at + len as u64 <= open.end() {
                    open.overlay(at, out);
                    return Ok(());
                }
                staged.push(Arc::new(Chunk {
                    at: open.at,
                    bytes: open.bytes.clone(),
                    serial: open.serial,
                }));
            }
            staged
        };
        self.note(self.file.read_exact_at(out, at))?;
        for chunk in staged {
            chunk.overlay(at, out);
        }
        Ok(())
    }

    /// oldest piece up to `serial` to the device, or waits for one to
    /// arrive there
    fn write_one<'a>(
        &'a self,
        mut pieces: MutexGuard<'a, Pieces>,
        serial: u64,
    ) -> MutexGuard<'a, Pieces> {
        if (pieces.ready.front()).is_none_or(|chunk| chunk.serial > serial) {
            return self.wait(pieces);
        }
        let Some(chunk) = pieces.ready.pop_front() else {
            return pieces;
        };
        pieces.leaving.push(chunk.clone());
        drop(pieces);
        let done = self.note(self.file.write_all_at(&chunk.bytes, chunk.at));
        let mut pieces = self.pieces();
        pieces.leaving.retain(|other| !Arc::ptr_eq(other, &chunk));
        if done.is_err() {
            pieces.lost.push(chunk);
        } else if let Ok(mut chunk) = Arc::try_unwrap(chunk) {
            // a reader may still hold it
            chunk.bytes.clear();
            pieces.spare.push(chunk.bytes);
        }
        if pieces.waiters > 0 {
            self.left.notify_all();
        }
        pieces
    }

    /// what was written before the call is in the file after it
    fn empty(&self) -> io::Result<()> {
        let mut pieces = self.pieces();
        pieces.close_open();
        let newest = pieces.serial;
        // by itself: waking the thread takes longer than a small piece
        while pieces.owes(newest) {
            pieces = self.write_one(pieces, newest);
        }
        pieces.intact()
    }

    fn write_ready(&self) {
        let mut pieces = self.pieces();
        while !pieces.closed {
            pieces = match pieces.worth_a_thread() {
                true => self.write_one(pieces, u64::MAX),
                false => (self.ready.wait(pieces)).unwrap_or_else(|poisoned| poisoned.into_inner()),
            };
        }
    }

    pub fn flush(&self) -> io::Result<()> {
        self.empty()?;
        self.note(self.file.sync_data())
    }

    fn note<T>(&self, done: io::Result<T>) -> io::Result<T> {
        if let Err(e) = &done {
            self.pieces().trouble = e.raw_os_error();
        }
        done
    }

    pub fn trouble(&self) -> Option<io::Error> {
        self.pieces().trouble.map(io::Error::from_raw_os_error)
    }
}

/// ends the stage's thread, which holds the file, with the disk
pub(super) struct Writer(Arc<Stage>);

impl Writer {
    pub fn start(stage: &Arc<Stage>) -> Writer {
        let writer = stage.clone();
        thread::spawn(move || writer.write_ready());
        Writer(stage.clone())
    }
}

impl Drop for Writer {
    fn drop(&mut self) {
        self.0.pieces().closed = true;
        self.0.ready.notify_one();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs::OpenOptions;

    fn scratch(name: &str) -> (std::path::PathBuf, File) {
        let path = std::env::temp_dir().join(format!("firnfs-stage-{name}-{}", std::process::id()));
        let file = (OpenOptions::new().read(true).write(true))
            .create(true)
            .truncate(true)
            .open(&path)
            .unwrap();
        (path, file)
    }

    /// every byte reads back as last written, before, during and after
    /// it reaches the file, and all of it is there after a flush
    #[test]
    fn reads_see_writes_wherever_they_are() {
        const SIZE: usize = 8 << 20;
        let (path, file) = scratch("reads");
        file.set_len(SIZE as u64).unwrap();
        let stage = Stage::new(file);
        let writer = Writer::start(&stage);
        let mut model = vec![0u8; SIZE];
        let mut x = 88172645463325252u64;
        let mut next = move |n: usize| {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            (x % n as u64) as usize
        };
        let mut end = 0;
        for round in 0..20_000 {
            let len = match next(20) {
                0 => PIECE / 2 + next(PIECE),
                1..5 => next(60_000) + 1,
                _ => next(9000) + 1,
            };
            // mostly one after the other, as blocks are given out
            let at = match next(8) {
                0 => next(SIZE - len),
                _ if end + len < SIZE => end,
                _ => 0,
            };
            let pad = match next(3) {
                0 => len.min(next(100)),
                _ => 0,
            };
            let data = vec![round as u8 | 1; len - pad];
            stage.write(at as u64, &data, pad).unwrap();
            model[at..at + len - pad].copy_from_slice(&data);
            model[at + len - pad..at + len].fill(0);
            end = at + len;
            let (len, back) = (next(200_000) + 1, next(400_000));
            let at = end.saturating_sub(back).min(SIZE - len);
            let mut got = vec![0; len];
            stage.read(at as u64, &mut got).unwrap();
            assert!(got == model[at..at + len], "round {round}");
            if next(200) == 0 {
                stage.flush().unwrap();
                assert!(std::fs::read(&path).unwrap() == model, "round {round}");
            }
        }
        drop(writer);
        std::fs::remove_file(path).unwrap();
    }

    #[test]
    fn a_failed_write_fails_every_flush_after_it_and_no_read() {
        let (path, file) = scratch("fails");
        file.set_len(4096).unwrap();
        let stage = Stage::new(File::open(&path).unwrap());
        stage.write(0, &[1; 100], 0).unwrap();
        assert!(stage.flush().is_err());
        assert!(stage.flush().is_err());
        assert!(stage.write(0, &[1; 100], 0).is_err());
        assert_eq!(stage.trouble().unwrap().raw_os_error(), Some(9));
        // from memory: the file never got it
        let mut got = [0; 10];
        stage.read(50, &mut got).unwrap();
        assert_eq!(got, [1; 10]);
        std::fs::remove_file(path).unwrap();
    }
}
