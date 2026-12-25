// SPDX-License-Identifier: MIT
//! The bare-metal form: entry, console, exit, and counting instructions and stack.
//!
//! It runs at EL1 on an emulated board with semihosting: QEMU's `virt`, or a Raspberry Pi 5.
//! Its counts are exact when QEMU runs with `-icount`.

#![allow(unsafe_code)]

use core::arch::{asm, global_asm};
use core::ffi::CStr;
use core::fmt::{self, Write};
use core::panic::PanicInfo;

use crate::{measure, replay_all};

// A Raspberry Pi starts a program at EL2, and this goes on at EL1. The cores load and store
// eight bytes at any address, which needs normal memory with the MMU on. So one table maps the
// gibibyte that holds this program to itself, as normal write-back memory.
global_asm!(
    ".section .text.entry, \"ax\"",
    ".global entry",
    "entry:",
    "mrs x9, CurrentEL",
    "cmp x9, #(2 << 2)",
    "b.ne 2f",
    "mov x9, #(1 << 31)", // EL1 is AArch64.
    "msr hcr_el2, x9",
    "mov x9, #0x3c5", // EL1 with its own stack pointer, interrupts masked.
    "msr spsr_el2, x9",
    "adr x9, 2f",
    "msr elr_el2, x9",
    "isb",
    "eret",
    "2:",
    "adrp x9, stack_top",
    "add x9, x9, :lo12:stack_top",
    "mov sp, x9",
    "adrp x9, table",
    "lsr x11, x9, #30", // The gibibyte that the program is in.
    "lsl x10, x11, #30",
    "add x10, x10, #0x701", // A block: normal, inner shareable, accessed, read and write.
    "str x10, [x9, x11, lsl #3]",
    "dsb sy",
    "msr ttbr0_el1, x9",
    "mov x9, #0xff", // Attribute 0: normal, write-back.
    "msr mair_el1, x9",
    "mov x9, #0x3519", // 39-bit addresses, 4 KiB granule, cacheable table walks.
    "movk x9, #0x80, lsl #16", // No upper half.
    "movk x9, #1, lsl #32", // 36-bit physical addresses.
    "msr tcr_el1, x9",
    "isb",
    "tlbi vmalle1",
    "dsb sy",
    "isb",
    "mov x9, #0x1805", // MMU and caches on, no check of alignment.
    "movk x9, #0x30d0, lsl #16", // Bits that must be 1.
    "msr sctlr_el1, x9",
    "isb",
    "bl {run}",
    ".section .bss.table, \"aw\", @nobits",
    ".balign 4096",
    "table: .skip 4096",
    ".text",
    run = sym run,
);

/// Replays, measures and stops the machine with the result.
extern "C" fn run() -> ! {
    let good = replay_all(&mut Console);
    stop(u64::from(
        !(good && measure::measure(&mut Console).is_some()),
    ))
}

/// The memory that measured decoders work on. Only [`memory`] hands it out.
struct Regions(core::cell::UnsafeCell<([u8; INPUT], [u8; OUTPUT])>);

/// Bytes of input for measuring.
pub(crate) const INPUT: usize = 32 << 20;
/// Bytes of output for measuring.
pub(crate) const OUTPUT: usize = 64 << 20;

// SAFETY: the program has one thread.
unsafe impl Sync for Regions {}

static REGIONS: Regions = Regions(core::cell::UnsafeCell::new(([0; INPUT], [0; OUTPUT])));

/// Gives `measure` the two regions.
pub(crate) fn with_memory<T>(measure: impl FnOnce(&mut [u8; INPUT], &mut [u8; OUTPUT]) -> T) -> T {
    // SAFETY: only `run` gets here, once, so this is the only reference to the regions.
    let (input, output) = unsafe { &mut *REGIONS.0.get() };
    measure(input, output)
}

unsafe extern "C" {
    /// The lowest byte of the stack.
    static stack_bottom: u8;
}

/// How many bytes of stack a call takes below its caller's.
#[inline(never)]
pub(crate) fn stack_of(call: &mut dyn FnMut()) -> usize {
    /// What unused stack holds.
    const PAINT: u8 = 0xc3;
    let top: usize;
    let bottom = &raw const stack_bottom;
    // SAFETY: this paints the stack below the stack pointer, which nothing uses now.
    unsafe {
        asm!(
            "mov {top}, sp",
            "2:",
            "strb {paint:w}, [{at}], #1",
            "cmp {at}, {top}",
            "b.lo 2b",
            top = out(reg) top,
            at = inout(reg) bottom => _,
            paint = in(reg) u32::from(PAINT),
            options(nostack),
        );
    }
    call();
    let size = top.saturating_sub(bottom.addr());
    // SAFETY: the same memory, which is always mapped.
    let unused = (0..size).take_while(|at| unsafe { bottom.add(*at).read_volatile() } == PAINT);
    size.saturating_sub(unused.count())
}

/// Sets performance counter 0 back to 0, and forgets that it went past its 32 bits.
pub(crate) fn restart_counter() {
    // SAFETY: the program owns the performance monitor, and these registers affect no memory.
    unsafe {
        asm!(
            "msr pmcr_el0, {reset}", // On, and every event counter at 0.
            "isb",
            "msr pmovsclr_el0, {zero}",
            "isb",
            reset = in(reg) 3_u64,
            zero = in(reg) 1_u64,
            options(nostack, preserves_flags),
        );
    }
}

/// Whether performance counter 0 went past its 32 bits since it was set back.
pub(crate) fn counter_overflowed() -> bool {
    let flags: u64;
    // SAFETY: the program owns the performance monitor, and this only reads a register.
    unsafe {
        asm!(
            "mrs {flags}, pmovsclr_el0",
            flags = lateout(reg) flags,
            options(nostack, preserves_flags),
        );
    }
    flags & 1 != 0
}

/// Instructions retired so far, from performance counter 0. It has 32 bits, and
/// [`counter_overflowed`] says whether that was too few.
pub(crate) fn retired() -> u64 {
    /// The architectural event "instruction architecturally executed".
    const INST_RETIRED: u64 = 8;
    let count;
    // SAFETY: the program owns the performance monitor, and these registers affect no
    // memory. Setting them again to the same values keeps the count. Without `nomem`, no
    // load or store moves across.
    unsafe {
        asm!(
            "msr pmevtyper0_el0, {event}",
            "msr pmcntenset_el0, {one}",
            "msr pmcr_el0, {one}",
            "isb",
            "mrs {count}, pmevcntr0_el0",
            event = in(reg) INST_RETIRED,
            one = in(reg) 1_u64,
            count = lateout(reg) count,
            options(nostack, preserves_flags),
        );
    }
    count
}

/// The host's terminal, through semihosting.
pub(crate) struct Console;

impl Write for Console {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        /// `SYS_WRITEC`: print the byte at the given address.
        const WRITE_BYTE: u64 = 3;
        for byte in text.as_bytes() {
            semihost(WRITE_BYTE, core::ptr::from_ref(byte).cast());
        }
        Ok(())
    }
}

/// Ends the run with an exit code.
fn stop(code: u64) -> ! {
    /// `SYS_EXIT`, whose argument is a reason and a code.
    const EXIT: u64 = 0x18;
    /// `ADP_Stopped_ApplicationExit`.
    const FINISHED: u64 = 0x2_0026;
    let argument = [FINISHED, code];
    loop {
        semihost(EXIT, argument.as_ptr());
    }
}

/// A file on the host, open for reading.
pub(crate) struct File(u64);

impl File {
    /// Opens a file in the directory that the emulator runs in.
    pub(crate) fn open(name: &CStr) -> Option<Self> {
        /// `SYS_OPEN`: the name, how to open it, and the length of the name.
        const OPEN: u64 = 1;
        /// To read bytes.
        const READ_BYTES: u64 = 1;
        let argument = [
            name.as_ptr().expose_provenance() as u64,
            READ_BYTES,
            name.count_bytes() as u64,
        ];
        let handle = semihost(OPEN, argument.as_ptr());
        (handle != u64::MAX).then_some(Self(handle))
    }

    /// How many bytes the file has.
    pub(crate) fn length(&self) -> Option<usize> {
        /// `SYS_FLEN`: the file.
        const LENGTH: u64 = 0xc;
        usize::try_from(semihost(LENGTH, &raw const self.0)).ok()
    }

    /// Fills `to` with the next bytes. `None` if there are not so many.
    pub(crate) fn read(&mut self, to: &mut [u8]) -> Option<()> {
        /// `SYS_READ`: the file, where to, and how many bytes. It says how many it did not read.
        const READ: u64 = 6;
        let argument = [
            self.0,
            to.as_mut_ptr().expose_provenance() as u64,
            to.len() as u64,
        ];
        (semihost(READ, argument.as_ptr()) == 0).then_some(())
    }
}

/// Makes a semihosting call, and gives its answer.
fn semihost(operation: u64, argument: *const u64) -> u64 {
    let answer;
    // SAFETY: every caller passes a pointer to live data of the size that its operation reads. Only
    // `File::read` names memory to write to, which it has to itself.
    unsafe {
        asm!(
            "hlt #0xf000",
            inout("x0") operation => answer,
            in("x1") argument,
            options(nostack),
        );
    }
    answer
}

#[panic_handler]
fn panic(info: &PanicInfo<'_>) -> ! {
    let _ = writeln!(Console, "{info}");
    stop(1)
}
