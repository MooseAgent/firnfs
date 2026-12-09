use crate::model::BLOCK;
use vstd::prelude::*;

verus! {

/// How a body is divided: two log halves, then data blocks.
#[derive(Clone, Copy)]
pub struct Layout {
    /// Size of each log half.
    pub room: u64,
    /// Where data blocks start.
    pub data_at: u64,
    /// Number of data blocks.
    pub blocks: u64,
}

/// A log half below this is too small to be useful, so small bodies give
/// the logs a larger share.
pub const MIN_LOG: u64 = 1 << 20;

impl Layout {
    /// A 64th of the body per log half, at least `MIN_LOG` and at most a
    /// quarter, rounded down to whole blocks.
    pub open spec fn of(cap: nat) -> Layout {
        let share = cap / 64;
        let share = if share < MIN_LOG {
            MIN_LOG as nat
        } else {
            share
        };
        let share = if share > cap / 4 {
            cap / 4
        } else {
            share
        };
        let room = share / BLOCK as nat * BLOCK as nat;
        Layout { room: room as u64, data_at: (2 * room) as u64, blocks: ((cap - 2 * room) / BLOCK as int) as u64 }
    }

    pub fn new(cap: u64) -> (layout: Layout)
        ensures
            layout == Layout::of(cap as nat),
            layout.data_at == 2 * layout.room,
            layout.data_at + layout.blocks * BLOCK <= cap,
    {
        let share = cap / 64;
        let share = if share < MIN_LOG {
            MIN_LOG
        } else {
            share
        };
        let share = if share > cap / 4 {
            cap / 4
        } else {
            share
        };
        let room = share / BLOCK * BLOCK;
        Layout { room, data_at: 2 * room, blocks: (cap - 2 * room) / BLOCK }
    }

    /// Where log half `half` starts.
    pub open spec fn log_at(self, half: u64) -> int {
        if half == 0 {
            0
        } else {
            self.room as int
        }
    }

    pub open spec fn in_data(self, a: int) -> bool {
        self.data_at <= a < self.data_at + self.blocks * BLOCK
    }
}

} // verus!
