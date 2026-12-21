//! Low-level x86-64 GDT Descriptor definitions showcasing RattleBridge lowering passes:
//! - `#[repr(packed)]` -> lowered into safe `#[repr(C)] raw: [u8; 10]` + LE readers
//! - `#[repr(C)] enum` -> lowered into `#[repr(u32)]`
//! - `static mut` -> lowered into lock-free `AtomicU64`

#[repr(packed)]
#[derive(Copy, Clone)]
pub struct GdtPointer {
    pub limit: u16,
    pub base: u64,
}

#[repr(C)]
#[derive(Copy, Clone)]
pub enum PrivilegeLevel {
    Ring0 = 0,
    Ring3 = 3,
}

static mut GDT_RELOAD_COUNT: u64 = 0;

pub fn ring_to_rpl(level: PrivilegeLevel) -> u16 {
    match level {
        PrivilegeLevel::Ring0 => 0,
        PrivilegeLevel::Ring3 => 3,
    }
}
