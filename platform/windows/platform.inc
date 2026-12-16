/*
 * Windows platform metadata for core and shell assembly (PE/COFF).
 * Core files call these macros so that one instruction sequence serves every OS.
 * Each core file sets ISA_X86_64 or ISA_ARM64 before it includes this file.
 */

/* A global function, with an SEH unwind record. */
.macro FUNCTION name
    .text
    .globl \name
    .def \name
    .scl 2
    .type 32
    .endef
    .p2align 4
\name:
    .seh_proc \name
.endm

.macro END_FUNCTION name
    .seh_endproc
.endm

/* Unwind metadata for frame changes (SEH unwind codes in .pdata and .xdata). */
.macro UNWIND_ALLOC bytes
    .seh_stackalloc \bytes
.endm

.macro UNWIND_PUSH reg
    .seh_pushreg \reg
.endm

.macro UNWIND_POP reg
.endm

.macro UNWIND_NOP
    .seh_nop
.endm

.macro UNWIND_END_PROLOGUE
    .seh_endprologue
.endm

/* ARM64 SEH describes each epilogue. x64 SEH reads a canonical epilogue from the code. */
.macro UNWIND_BEGIN_EPILOGUE
.ifdef ISA_ARM64
    .seh_startepilogue
.endif
.endm

.macro UNWIND_FREE bytes
.ifdef ISA_ARM64
    .seh_stackalloc \bytes
.endif
.endm

.macro UNWIND_END_EPILOGUE
.ifdef ISA_ARM64
    .seh_endepilogue
.endif
.endm

/* A local function: an SEH unwind record, no export. */
.macro LOCAL_FUNCTION name, alignment=4
    .text
    .def \name
    .scl 3
    .type 32
    .endef
    .p2align \alignment
\name:
    .seh_proc \name
.endm

/* Call a global function: of this library, or of a dependency. */
.macro CALL_GLOBAL name
.ifdef ISA_ARM64
    bl      \name
.else
    call    \name
.endif
.endm

/* ARM64 frame records and saved register pairs (SEH unwind codes). */
.macro UNWIND_SAVE_FPLR_X bytes
    .seh_save_fplr_x \bytes
.endm

/* ARM64 may vary the working stack after establishing the frame pointer.
 * DWARF uses SP-relative offsets. Windows unwinds from the saved FP. */
.macro UNWIND_FRAME_ALLOC bytes
.endm

.macro UNWIND_FRAME_RESTORE bytes
.endm

.macro UNWIND_SET_FP
    .seh_set_fp
.endm

.macro UNWIND_SAVE_REGP first, second, offset, bytes
    .seh_save_regp \first, \offset
.endm

.macro UNWIND_RESTORE_REGP first, second, offset
    .seh_save_regp \first, \offset
.endm

.macro UNWIND_RESTORE_FPLR_X bytes
    .seh_save_fplr_x \bytes
.endm
