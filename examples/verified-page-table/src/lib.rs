#![no_std]

//! x86_64 4-Level Page Table & Physical Frame Helper (`verified-page-table`)
//! Exercises RattleBridge v1.1.0 Interprocedural TNum Alignment Propagation,
//! Guarded Subtraction (RelationalOrder), and Automatic Loop Invariant Synthesis.

pub const PAGE_SIZE: u64 = 1 << 12;
pub const PAGE_MASK: u64 = 0xFFFFFFFFFFFFF000;
pub const PTE_PRESENT: u64 = 1;
pub const PTE_WRITABLE: u64 = 2;

/// Aligns a physical address down to a 4096-byte page boundary.
/// `rb-analysis` proves `(result & 4095) ≡ 0`.
pub fn page_align_down(phys: u64) -> u64 {
    phys & PAGE_MASK
}

/// Computes the 8-byte aligned metadata header inside the aligned physical frame.
/// Interprocedural `TNum` propagation proves `(result & 7) ≡ 0` across the call!
pub fn frame_header_addr(raw_phys: u64) -> u64 {
    page_align_down(raw_phys).wrapping_add(8)
}

/// Extracts the 9-bit PML4 index (0..=511) from a virtual address.
/// `rb-analysis` proves `result <= 511`.
pub fn pml4_index(virt: u64) -> u64 {
    (virt >> 39) & 0x1FF
}

/// Safe frame delta without underflow (statically discharged via `RelationalOrder`).
pub fn frame_delta(high_frame: u64, low_frame: u64) -> u64 {
    if high_frame < low_frame {
        0
    } else {
        high_frame - low_frame
    }
}

/// Counts populated slots in a 64-entry page-table bitmap word.
/// Synthesizes loop invariant `0 ≤ now.i ∧ now.i ≤ 64` and termination measure `64 - now.i`.
pub fn count_mapped_pages(bitmap: u64) -> u64 {
    let mut count: u64 = 0;
    let mut i: u64 = 0;
    while i < 64 {
        if ((bitmap >> i) & 1) != 0 {
            count = count.wrapping_add(1);
        }
        i = i.wrapping_add(1);
    }
    count
}
