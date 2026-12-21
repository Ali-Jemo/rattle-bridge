#![no_std]

//! Example `#![no_std]` Rust OS Kernel Page-Frame Allocator logic.
//!
//! Test Direction A (Rust -> RBIR -> Native Rattle):
//!   cargo run --bin rbridge -- audit examples/kernel-allocator/src/lib.rs
//!   cargo run --bin rbridge -- inspect examples/kernel-allocator/src/lib.rs
//!   cargo run --bin rbridge -- convert examples/kernel-allocator/src/lib.rs --to rattle --dialect plain --out /tmp/out-rattle

pub const PAGE_SIZE: u64 = 4096;

#[repr(C)]
#[derive(Copy, Clone)]
pub enum FrameStatus {
    Free = 0,
    Allocated = 1,
    Reserved = 2,
}

#[repr(C)]
pub struct PhysicalRange {
    pub start_addr: u64,
    pub frame_count: u64,
}

pub fn align_up(addr: u64, align: u64) -> u64 {
    let mask = align - 1;
    (addr + mask) & (!mask)
}

pub fn align_down(addr: u64, align: u64) -> u64 {
    let mask = align - 1;
    addr & (!mask)
}

pub fn frames_needed(bytes: u64) -> u64 {
    if bytes == 0 {
        return 0;
    }
    let aligned = align_up(bytes, PAGE_SIZE);
    aligned / PAGE_SIZE
}

pub fn count_set_bits(mut word: u64) -> u64 {
    let mut count: u64 = 0;
    while word != 0 {
        count += word & 1;
        word >>= 1;
    }
    count
}

fn unused_internal_debug_helper(x: u64) -> u64 {
    x + 1
}
