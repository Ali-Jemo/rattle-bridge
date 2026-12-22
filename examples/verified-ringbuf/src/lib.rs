#![no_std]

//! Lock-Free Power-of-Two Kernel Ring Buffer (`verified-ringbuf`)
//! Exercises RattleBridge v1.2.0:
//! - `impl` method formal verification with `self.<field>` tracking
//! - Tight postcondition auto-injection (`result <= 63`)
//! - Relational underflow discharge (`self.head >= self.tail`)
//! - Concrete Counterexample Witness synthesis on unguarded division

pub const RING_CAP: u64 = 64;
pub const RING_MASK: u64 = 63;

#[repr(C)]
#[derive(Copy, Clone)]
pub struct RingBuf {
    pub head: u64,
    pub tail: u64,
}

impl RingBuf {
    /// Masks any ring index into `[0, 63]`. `rb-analysis` proves `result <= 63`.
    pub fn mask_index(&self, raw: u64) -> u64 {
        raw & RING_MASK
    }

    /// Computes occupied entries safely without underflow (`RelationalOrder` on `self.head >= self.tail`).
    pub fn available(&self) -> u64 {
        if self.head < self.tail {
            0
        } else {
            self.head - self.tail
        }
    }
}

/// Computes integer fill ratio — intentionally unguarded on `cap` so `rb-analysis`
/// synthesizes a concrete counterexample witness (`cap = 0`)!
pub fn fill_ratio_percent(used: u64, cap: u64) -> u64 {
    (used.wrapping_mul(100)) / cap
}
