import Proofs.BlsFp12CyclotomicPow.ARMDispatch
import Proofs.BlsFp12CyclotomicPow.ARMSquareRun

set_option autoImplicit false
set_option maxRecDepth 18000

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (enteredState frameMem restoreCode restoreState return_code
  restored_register savedRegister writeWords_word read64_eq_of_cells frameReturnEvents restore_code_events)

structure RestoredWrapper (initial ready out : Arm64.State) : Prop where
  pc : out.pc = initial.readReg64 .lr
  stack : out.sp = initial.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = initial.readReg64 (savedRegister i.val)
  mem : out.mem = ready.mem
  platform : PlatformFrame initial out

theorem finish_wrapper {base : BitVec 64} {c : Invocation base} {s : Arm64.State} (ctx : Context c s)
    (regs : LoopRegisters c s) (early : Bool)
    (pc : s.pc = base + BitVec.ofNat 64 (if early then 216 else 600)) :
    LinkedExecution base s (frameReturnEvents s.pc s.sp 96#64 (c.cpu.readReg64 .lr))
      (runDecoded (restoreCode 96#64) s) ∧ RestoredWrapper c.cpu s (runDecoded (restoreCode 96#64) s) := by
  have reads (i : Fin 12) : s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * (i.val : Nat))) 8 = true := by
    apply ctx.readable
    apply readable_bytes
    intro j hj
    apply c.readStack
    apply save_inside c
    rw [regs.stack, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (save_valid c) _ (by change _ < 96; have := i.isLt; omega)
  have words (i : Fin 12) : s.mem.read64 (s.sp + BitVec.ofNat 64 (8 * (i.val : Nat))) =
      c.cpu.readReg64 (savedRegister i.val) := by
    have agrees : s.mem.read64 (s.sp + BitVec.ofNat 64 (8 * (i.val : Nat))) =
        (frameMem c.cpu 96#64).read64 (s.sp + BitVec.ofNat 64 (8 * (i.val : Nat))) := by
      apply read64_eq_of_cells _
      intro j
      apply regs.saved
      rw [regs.stack, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ (save_valid c) _ (by
        change _ < 96
        have := i.isLt
        have := j.isLt
        omega)
    rw [agrees, regs.stack, save_base]
    exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)
  have returnedPlatform : PlatformFrame c.cpu (restoreState s 96#64) := by
    rw [← return_code _ _ regs.stackAligned reads]
    exact regs.platform.trans (platform_of_frame (fun n => n == 18) rfl (by decide +kernel))
  have restored : RestoredWrapper c.cpu s (runDecoded (restoreCode 96#64) s) := by
    rw [return_code _ _ regs.stackAligned reads]
    refine ⟨words 1, ?_, regs.live, fun i => (restored_register _ _ i).trans (words i), rfl, returnedPlatform⟩
    change s.sp + 96#64 = c.cpu.sp
    rw [regs.stack, save_base, BitVec.sub_add_cancel]
  have code : Crypto.Poly1305.ARM64.checkStraightLine program (if early then 216 else 600)
      (restoreCode 96#64) = true := by
    cases early
    · exact straight_line_fragments.2.2.2.2.2.2.2.2
    · exact straight_line_fragments.2.2.1
  have trace := fragment_exact ctx code pc restored.live
  have observation := restore_code_events s 96#64 regs.stackAligned reads
  rw [show s.mem.read64 (s.sp + 8#64) = c.cpu.readReg64 .lr from words 1] at observation
  rw [observation] at trace
  exact ⟨trace, restored⟩

end Crypto.BlsFp12CyclotomicPow.ARM64
