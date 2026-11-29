import Proofs.HKDFSHA256.RISCV64Extract
import Proofs.HMACSHA256.RISCV64FrameTrace

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.RISCV64
open Crypto.HMACSHA256.RISCV64 (routineAddress RoutineGrant RangeAllowed
  ProgramExecution enterCode returnCode enteredFrame restoredFrame enter_frame return_frame
  HmacRoutine localBodies linked_range_observes routine_readonly_of_exec runOpsEvents
  frame_prologue_allowed frame_epilogue_allowed entered_decoded returned_decoded)

theorem expand_prologue_fetched (base : Addr) (s : CPU)
    (pc : s.pc = routineAddress base expand) (code : RoutineGrant base expand s.mem)
    (align : (s.reg 2#5 - 208#64).toNat % 8 = 0)
    (writable : s.mem.canWrite (s.reg 2#5 - 208#64) 208 = true) :
    ProgramExecution base s (runOpsEvents (enterCode .hkdfExpand) s) (enteredFrame .hkdfExpand s) := by
  exact (linked_range_observes (by simp [localBodies, HmacRoutine.image]) (enter_frame .hkdfExpand s) code.loaded
    (routine_readonly_of_exec code.executable)
    (frame_prologue_allowed .hkdfExpand base s pc code.aligned code.executable align writable)
    (entered_decoded .hkdfExpand)).1

theorem expand_epilogue_fetched (base : Addr) (s : CPU)
    (pc : s.pc = routineAddress base expand + 0x1cc#64) (code : RoutineGrant base expand s.mem)
    (align : (s.reg 2#5).toNat % 8 = 0)
    (readable : s.mem.canRead (s.reg 2#5) 208 = true) :
    ProgramExecution base s (runOpsEvents (returnCode .hkdfExpand) s) (restoredFrame .hkdfExpand s) := by
  exact (linked_range_observes (by simp [localBodies, HmacRoutine.image]) (return_frame .hkdfExpand s) code.loaded
    (routine_readonly_of_exec code.executable)
    (frame_epilogue_allowed .hkdfExpand base s pc code.aligned code.executable align readable)
    (returned_decoded .hkdfExpand)).1

end Crypto.HKDFSHA256.RISCV64
