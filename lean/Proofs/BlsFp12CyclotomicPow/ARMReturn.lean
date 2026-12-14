import Proofs.BlsFp12CyclotomicPow.ARMDispatch
import Proofs.BlsFp12CyclotomicPow.ARMSquareRun

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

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
  status : out.readReg64 .x0 = 0#64

open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (addImm run_append)

def cleanup : List Arm64.Instr :=
  [.moveWide .W64 .MOVZ .x0 0#16 0, addImm .sp .sp 576]

def releaseEvents (pc sp lr : BitVec 64) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,[]⟩, ⟨pc+4#64,pc+8#64,sp,sp+576#64,[]⟩] ++
    frameReturnEvents (pc+8#64) (sp+576#64) 96#64 lr

theorem cleanup_effect (s : Arm64.State) :
    let t := runDecoded cleanup s
    t.sp = s.sp + 576#64 ∧ t.pc = s.pc + 8#64 ∧ t.readReg64 .x0 = 0#64 ∧
    decodedEvents cleanup s =
      [⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩, ⟨s.pc+4#64,s.pc+8#64,s.sp,s.sp+576#64,[]⟩] := by
  simp (config := {decide := true}) [cleanup, addImm, runDecoded, decodedEvents, instructionObservation,
    dataAccesses, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
    Arm64.execMoveWide, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64,
    Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.advancePC, BitVec.add_assoc]

theorem finish_wrapper {base : BitVec 64} {c : Invocation base} {s : Arm64.State} (ctx : Context c s)
    (regs : LoopRegisters c s) (pc : s.pc = base + 344#64) :
    LinkedExecution base s (releaseEvents s.pc s.sp (c.cpu.readReg64 .lr))
      (runDecoded release s) ∧ RestoredWrapper c.cpu s (runDecoded release s) := by
  let t := runDecoded cleanup s
  have eff := cleanup_effect s
  have stack : t.sp = (saveArea c.cpu).base := by
    rw [show t.sp = _ from eff.1, regs.stack, scratch_base, save_base]
    bv_omega
  have aligned : t.spAligned = true := by
    rw [Arm64.State.spAligned, stack, save_base]
    simp [save_alignment _ (by simpa [Arm64.State.spAligned] using c.stackAligned : c.cpu.sp &&& 15#64 = 0#64)]
  have reads (i : Fin 12) : s.mem.canRead (t.sp + BitVec.ofNat 64 (8 * (i.val : Nat))) 8 = true := by
    apply ctx.readable
    apply readable_bytes
    intro j hj
    apply c.readStack
    apply save_inside c
    rw [stack, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (save_valid c) _ (by change _ < 96; have := i.isLt; omega)
  have words (i : Fin 12) : s.mem.read64 (t.sp + BitVec.ofNat 64 (8 * (i.val : Nat))) =
      c.cpu.readReg64 (savedRegister i.val) := by
    have agrees : s.mem.read64 (t.sp + BitVec.ofNat 64 (8 * (i.val : Nat))) =
        (frameMem c.cpu 96#64).read64 (t.sp + BitVec.ofNat 64 (8 * (i.val : Nat))) := by
      apply read64_eq_of_cells _
      intro j
      apply regs.saved
      rw [stack, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ (save_valid c) _ (by
        change _ < 96
        have := i.isLt
        have := j.isLt
        omega)
    rw [agrees, stack, save_base]
    exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)
  have returnedPlatform : PlatformFrame c.cpu (restoreState t 96#64) := by
    rw [← return_code _ _ aligned reads]
    exact regs.platform.trans ((platform_of_frame (s := s) (ops := cleanup) (fun n => n == 18)
      rfl (by decide +kernel)).trans (platform_of_frame (fun n => n == 18) rfl (by decide +kernel)))
  have restored : RestoredWrapper c.cpu s (runDecoded release s) := by
    change RestoredWrapper c.cpu s (runDecoded (restoreCode 96#64) t)
    rw [return_code _ _ aligned reads]
    refine ⟨words 1, ?_, regs.live, fun i => (restored_register _ _ i).trans (words i), rfl,
      returnedPlatform, eff.2.2.1⟩
    change t.sp + 96#64 = c.cpu.sp
    rw [stack, save_base, BitVec.sub_add_cancel]
  have trace := fragment_exact (offset := 344) ctx straight_line_fragments.2.2.2.2.2.2.2.2.2.2 pc restored.live
  have observation := restore_code_events t 96#64 aligned reads
  rw [show t.mem.read64 (t.sp + 8#64) = c.cpu.readReg64 .lr from words 1] at observation
  refine ⟨?_, restored⟩
  have obs : decodedEvents release s = releaseEvents s.pc s.sp (c.cpu.readReg64 .lr) := by
    change decodedEvents (cleanup ++ restoreCode 96#64) s = _
    rw [decodedEvents_append, eff.2.2.2, observation, eff.1, eff.2.1]
    rfl
  rwa [obs] at trace

end Crypto.BlsFp12CyclotomicPow.ARM64
