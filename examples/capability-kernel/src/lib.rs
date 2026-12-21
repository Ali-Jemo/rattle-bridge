#![no_std]

//! Capability-Based x86_64 Kernel Subsystem Example (v0.3.0)
//!
//! Showcases:
//! - Compile-time constant folding (`1 << 12` -> `4096`)
//! - `union` register overlay lowering -> safe `#[repr(C)] raw: [u8; 8]` + LE read/write
//! - `#[repr(packed)]` IDT descriptor lowering -> safe `#[repr(C)] raw: [u8; 10]` + LE read/write
//! - Automatic Rattle contract synthesis (`requires unit_nonzero { unit ≢ 0 }`, `#[total]`)
//! - Differential Execution Verification (`rbridge verify examples/capability-kernel/src/lib.rs`)

pub const PAGE_SIZE: u64 = 1 << 12;
pub const CAP_READ: u64 = 1 << 0;
pub const CAP_WRITE: u64 = 1 << 1;
pub const CAP_EXEC: u64 = 1 << 2;
pub const CAP_GRANT: u64 = 1 << 3;

pub union CapWord {
    pub full: u64,
    pub rights_lo: u32,
}

#[repr(packed)]
#[derive(Copy, Clone)]
pub struct IdtGate {
    pub offset_low: u16,
    pub selector: u16,
    pub flags: u16,
    pub offset_mid: u16,
}

/// Checks whether a capability token grants all requested rights bits.
pub fn cap_has_rights(token_rights: u64, required: u64) -> bool {
    (token_rights & required) == required
}

/// Attenuates (restricts) a capability token; never amplifies rights.
pub fn cap_attenuate(parent_rights: u64, mask: u64) -> u64 {
    parent_rights & mask
}

/// Computes pages required for `bytes` divided by `unit` (synthesizes `requires { unit ≢ 0 }`).
pub fn pages_for_region(bytes: u64, unit: u64) -> u64 {
    if bytes == 0 {
        return 0;
    }
    ((bytes - 1) / unit) + 1
}

/// Counts active capability permission bits in a 64-bit capability mask.
pub fn count_rights(mut mask: u64) -> u64 {
    let mut n: u64 = 0;
    while mask != 0 {
        n += mask & 1;
        mask >>= 1;
    }
    n
}
