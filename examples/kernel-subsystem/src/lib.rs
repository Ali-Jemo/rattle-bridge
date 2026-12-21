#![no_std]

pub mod bitmap;
pub mod gdt;

pub const KERNEL_PAGE_SIZE: u64 = 4096;

pub fn total_memory_bytes(frames: u64) -> u64 {
    frames * KERNEL_PAGE_SIZE
}
