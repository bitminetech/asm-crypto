import Proofs.BlsFp12MulStandard.ARMStages
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsFp12MulStandard.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (callerLeave run_append leave_caller releaseLocals)
open Crypto.HMACSHA256.ARM64 (restoreState restored_register read64_eq_of_cells savedRegister
  writeWords_word frameMem decodedEvents decodedEvents_append restore_code_events frameReturnEvents)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)

def quiet (pc sp : Address) : InstructionObservation := ⟨pc, pc + 4#64, sp, sp, []⟩

def success : Instr := .moveWide .W64 .MOVZ .x0 0 0

def statusWritten (s : State) : State := runDecoded [success] s

def released (s : State) : State := releaseLocals (statusWritten s) 1152

def completed (s : State) : State := runDecoded leave s

theorem status_written (s : State) :
    statusWritten s = (s.writeReg64 .x0 0#64).advancePC := by
  rfl

private theorem status_event (s : State) : instructionObservation success s = quiet s.pc s.sp := by
  unfold instructionObservation
  change (⟨s.pc, (statusWritten s).pc, s.sp, (statusWritten s).sp, dataAccesses success s⟩ : InstructionObservation) = _
  rw [status_written]
  rfl

private theorem release_event (s : State) :
    instructionObservation (Crypto.Poly1305.ARM64.addImm .sp .sp 1152) (statusWritten s) =
      ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp + 1152#64, []⟩ := by
  unfold instructionObservation
  rw [show execInstWithSvc noSyscalls (Crypto.Poly1305.ARM64.addImm .sp .sp 1152)
    (statusWritten s) = released s from Crypto.Poly1305.ARM64.release_locals _ _]
  rw [released, status_written]
  simp [releaseLocals, State.writeReg64, State.advancePC, RegFile.write, BitVec.add_assoc, dataAccesses, Crypto.Poly1305.ARM64.addImm]

def exitEvents (pc sp lr : Address) : List InstructionObservation :=
  quiet pc sp :: ⟨pc + 4#64, pc + 8#64, sp, sp + 1152#64, []⟩ ::
    frameReturnEvents (pc + 8#64) (sp + 1152#64) 96#64 lr

structure Finished (origin before : State) : Prop where
  memory : (completed before).mem = before.mem
  pc : (completed before).pc = origin.readReg64 .lr
  sp : (completed before).sp = origin.sp
  live : (completed before).status = .Running
  status : (completed before).readReg64 .x0 = 0#64
  savedWords : ∀ i : Fin 12,
    (completed before).readReg64 (savedRegister i.val) = origin.readReg64 (savedRegister i.val)
  events : decodedEvents leave before = exitEvents before.pc before.sp (origin.readReg64 .lr)

theorem saved_outside_child {base : Address} (c : Invocation base) (p : Address)
    (member : (saved c.cpu).Contains p) : ¬(layout c.cpu).child.Contains p := by
  intro hit
  exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ (frame_valid c)
    (by decide : 0 + 1744 ≤ 2896) (by change 2896 + 96 ≤ 2992; decide) p ⟨hit, member⟩

theorem saved_outside_work {base : Address} (c : Invocation base) (p : Address)
    (member : (saved c.cpu).Contains p) : ¬((layout c.cpu).region .scratch).Contains p := by
  rw [work_slice]
  intro hit
  exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ (frame_valid c)
    (by decide : 1744 + 576 ≤ 2896) (by change 2896 + 96 ≤ 2992; decide) p ⟨hit, member⟩

theorem saved_outside_sums {base : Address} (c : Invocation base) (p : Address)
    (member : (saved c.cpu).Contains p) : ¬((layout c.cpu).region .sums).Contains p := by
  rw [sums_slice]
  intro hit
  exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ (frame_valid c)
    (by decide : 2320 + 576 ≤ 2896) (by change 2896 + 96 ≤ 2992; decide) p ⟨hit, member⟩

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
theorem finish {base : Address} (c : Invocation base) {s : State}
    (tail : Cursor base c.cpu s 184)
    (kept : ∀ p, (saved c.cpu).Contains p → s.mem.cells p = (frameMem c.cpu 96#64).cells p) :
    Finished c.cpu s := by
  have stack : (released s).sp = c.cpu.sp - 96#64 := by
    unfold released
    rw [status_written]
    change s.sp + 1152#64 = c.cpu.sp - 96#64
    rw [tail.pointers.work]
    change c.cpu.sp - 1248#64 + 1152#64 = _
    bv_omega
  have live : (statusWritten s).status = .Running := by rw [status_written]; exact tail.live
  have mem : (released s).mem = s.mem := by
    unfold released
    rw [status_written]
    rfl
  have spReady : (released s).spAligned = true := by
    rw [State.spAligned, stack,
      Crypto.BlsFpToBytes.ARM64.stack_aligned_sub c.cpu.sp 96#64 (eq_of_beq c.alignedSP) (by decide)]
    decide
  have canRead (i : Fin 12) : (released s).mem.canRead ((released s).sp + BitVec.ofNat 64 (8 * Fin.val i)) 8 = true := by
    rw [mem, stack, ← saved_base]
    exact caller_region_read _ _ (saved_valid c)
      (fun p hit => tail.context.read p (c.readStack p (saved_inside c p hit))) _ _
      (by change _ ≤ 96; have := i.isLt; omega)
  have original (i : Fin 12) : (released s).mem.read64 ((released s).sp + BitVec.ofNat 64 (8 * Fin.val i)) =
      c.cpu.readReg64 (savedRegister i.val) := by
    rw [mem, stack]
    have shared : s.mem.read64 (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * Fin.val i)) =
        (frameMem c.cpu 96#64).read64 (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * Fin.val i)) := by
      apply read64_eq_of_cells
      intro j
      rw [← saved_base, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact kept _ (caller_region_contains_offset _ (saved_valid c) (8 * Fin.val i + j.val)
        (by change _ < 96; have := i.isLt; have := j.isLt; omega))
    rw [shared, frameMem]
    exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)
  have release_run : runDecoded [Crypto.Poly1305.ARM64.addImm .sp .sp 1152] (statusWritten s) = released s :=
    Crypto.Poly1305.ARM64.release_locals _ _
  have returned : completed s = restoreState (released s) 96#64 := by
    unfold completed
    change runDecoded ([success] ++ callerLeave 1152) s = _
    rw [run_append]
    exact leave_caller (statusWritten s) 1152 spReady canRead
  have events : decodedEvents leave s = exitEvents s.pc s.sp (c.cpu.readReg64 .lr) := by
    change decodedEvents ([success] ++ ([Crypto.Poly1305.ARM64.addImm .sp .sp 1152] ++
      Crypto.HMACSHA256.ARM64.restoreCode 96#64)) s = _
    rw [decodedEvents_append, decodedEvents_append]
    change [instructionObservation success s] ++
      ([instructionObservation (Crypto.Poly1305.ARM64.addImm .sp .sp 1152) (statusWritten s)] ++
        decodedEvents (Crypto.HMACSHA256.ARM64.restoreCode 96#64) (runDecoded
          [Crypto.Poly1305.ARM64.addImm .sp .sp 1152] (statusWritten s))) = _
    rw [status_event, release_event]
    rw [release_run]
    rw [restore_code_events _ _ spReady canRead, show (released s).mem.read64 ((released s).sp + 8#64) =
      c.cpu.readReg64 .lr from original ⟨1, by decide⟩]
    have releasePC : (released s).pc = s.pc + 8#64 := by
      unfold released
      rw [status_written]
      change s.pc + 4#64 + 4#64 = _
      rw [BitVec.add_assoc]
      rfl
    have releaseSP : (released s).sp = s.sp + 1152#64 := by
      unfold released
      rw [status_written]
      rfl
    rw [releasePC, releaseSP]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, events⟩
  · rw [returned]; exact mem
  · rw [returned]; exact original ⟨1, by decide⟩
  · rw [returned]
    change (released s).sp + 96#64 = c.cpu.sp
    rw [stack, BitVec.sub_add_cancel]
  · rw [returned]; exact live
  · rw [returned, released, status_written]
    rfl
  · intro i
    rw [returned]
    exact (restored_register _ _ i).trans (original i)

end Crypto.BlsFp12MulStandard.ARM64
