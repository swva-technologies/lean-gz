/* SPDX-License-Identifier: MIT */
/* The test program. The build script gives `base`, an address in the emulated board's RAM.
   The program and all it uses stay in one gibibyte. */
ENTRY(entry)
SECTIONS
{
  . = base;
  .text : { KEEP(*(.text.entry)) *(.text .text.*) }
  .rodata : { *(.rodata .rodata.*) }
  .data : { *(.data .data.*) }
  .bss (NOLOAD) : { *(.bss .bss.*) }
  .stack (NOLOAD) : ALIGN(16) { stack_bottom = .; . += 0x20000; stack_top = .; }
  /DISCARD/ : { *(.eh_frame*) *(.comment) }
}
