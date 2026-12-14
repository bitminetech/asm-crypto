import Proofs.HKDFSHA256.ARM64ExpandGuard

namespace Crypto.HKDFSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Baseline Crypto.Reference
open Crypto.HMACSHA256.ARM64 (frameReturnEvents restore_code_events Addr LinkedExecution decodeRange rangeEvents restoreState savedRegister
  restored_register routineAddress frameMem stack_mask writeWords_word read64_eq_of_cells
  GrantsPreserved localBodies runRange return_code)

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem ExpandLocalMemory.return_from {base s b prk info length code}
    (c : ExpandLocalMemory base s b prk info length code)
    {t : Arm64.State} (grants : GrantsPreserved s.mem t.mem)
    (loaded : (expandProgram base).CodeLoaded t.mem)
    (pc : t.pc = routineAddress base expand + 0x1e4#64) (live : t.status = .Running)
    (sp : t.sp = localStack s)
    (preserved : ∀ p, (savedFrame s).Contains p → t.mem.cells p = (frameMem s 192#64).cells p) :
    let out := restoreState t 192#64
    ProfileExpandLocal base t (rangeEvents expand 0x1e4 7 t) out ∧
      out.sp = s.sp ∧ out.pc = s.readReg64 .lr ∧ out.status = .Running ∧ out.mem = t.mem ∧
      out.readReg64 .x0 = t.readReg64 .x0 ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
      rangeEvents expand 0x1e4 7 t = frameReturnEvents t.pc t.sp 192#64 (s.readReg64 .lr) := by
  let out := restoreState t 192#64
  have aligned : t.spAligned = true := by
    rw [Arm64.State.spAligned, sp, stack_mask _ c.local_alignment]
    rfl
  have read (i : Fin 12) : t.mem.canRead (t.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [sp]
    exact grants.read _ _ (c.local_read (8 * i.val) 8 (by have := i.isLt; omega))
  have ran : runRange expand 0x1e4 7 t = some out := by
    rw [runRange, expand_restore_decoded, Option.map_some, return_code _ _ aligned read]
  have actual := (profile_expand_range pc (by decide) loaded (by decide +kernel) ran live).1
  have savedWord (i : Fin 12) :
      t.mem.read64 (t.sp + BitVec.ofNat 64 (8 * i.val)) = s.readReg64 (savedRegister i.val) := by
    rw [sp]
    have sameWord : t.mem.read64 (localStack s + BitVec.ofNat 64 (8 * i.val)) =
        (frameMem s 192#64).read64 (localStack s + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact preserved _ (caller_region_contains_offset (savedFrame s) c.saved_valid (8 * i.val + j.val) (by
        change 8 * i.val + j.val < 96
        have := i.isLt
        have := j.isLt
        omega))
    exact sameWord.trans (writeWords_word s.mem (localStack s) (fun n => s.readReg64 (savedRegister n))
      12 i.val i.isLt (by decide))
  refine ⟨actual, ?_, ?_, live, rfl, rfl, fun i => (restored_register t 192#64 i).trans (savedWord i), ?_⟩
  · change t.sp + 192#64 = s.sp
    rw [sp, localStack, BitVec.sub_add_cancel]
  · exact savedWord ⟨1, by decide⟩
  · have link : t.mem.read64 (t.sp + 8#64) = s.readReg64 .lr := savedWord ⟨1, by decide⟩
    simpa only [rangeEvents, expand_restore_decoded, Option.getD_some, link] using
      restore_code_events t 192#64 aligned read

theorem ExpandCall.return_from {base s b prk info length} (c : ExpandCall base s b prk info length)
    {t : Arm64.State} {events : List InstructionObservation} (through : LinkedExecution base s events t)
    (pc : t.pc = routineAddress base expand + 0x1e4#64) (live : t.status = .Running)
    (sp : t.sp = localStack s)
    (preserved : ∀ p, (savedFrame s).Contains p → t.mem.cells p = (frameMem s 192#64).cells p) :
    let out := restoreState t 192#64
    LinkedExecution base t (rangeEvents expand 0x1e4 7 t) out ∧
      out.sp = s.sp ∧ out.pc = s.readReg64 .lr ∧ out.status = .Running ∧ out.mem = t.mem ∧
      out.readReg64 .x0 = t.readReg64 .x0 ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
      rangeEvents expand 0x1e4 7 t = frameReturnEvents t.pc t.sp 192#64 (s.readReg64 .lr) := by
  obtain ⟨actual, result⟩ :=
    c.localMemory.return_from through.grants (through.keeps_code _ c.executable) pc live sp preserved
  exact ⟨actual.to_linked (by simp [localBodies]), result⟩

theorem ExpandLocalMemory.failure_execution {base s b prk info length code}
    (c : ExpandLocalMemory base s b prk info length code)
    (failure : expandStatus b prk info length ≠ 0) :
    ∃ out events, ProfileExpandLocal base s events out ∧ events.length ≤ 35 ∧
      ExpandResult b s out prk info length (fun _ => True) ∧
      events = preflightEvents b s info length ++ frameReturnEvents (routineAddress base expand + 0x1e4#64)
        (localStack s) 192#64 (s.readReg64 .lr) := by
  obtain ⟨checked, before, preflight, bound, result, beforeShape⟩ := c.toExpandFront.preflight
  obtain ⟨status, statusEq⟩ := Nat.exists_eq_succ_of_ne_zero failure
  have destination := result.destination
  rw [statusEq] at destination
  simp only at destination
  obtain ⟨tail, sp, pc, live, memory, resultReg, regs, afterShape⟩ :=
    c.return_from preflight.entry_grants (preflight.keeps_code c.executable) destination.1 result.live result.sp (fun p _ => congrArg (·.cells p) result.memory)
  refine ⟨_, _, preflight.append tail, ?_, ⟨?_, sp, pc, live, regs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have steps : (rangeEvents expand 0x1e4 7 checked).length = 7 := by
      simp [rangeEvents, expand_restore_decoded, Crypto.HMACSHA256.ARM64.restoreCode]
    rw [List.length_append, steps]
    omega
  · exact (resultReg.trans destination.2).trans
      (congrArg (BitVec.ofNat 64) statusEq.symm)
  · intro _ p _ outside
    rw [memory, result.memory]
    exact c.spill_frame p outside
  · intro success
    exact (failure success).elim
  · intro p _ outside _ _
    rw [memory, result.memory]
    exact c.spill_frame p (fun inside => outside (c.saved_inside p inside))
  · exact fun ok => (failure ok).elim
  · exact fun ok => (failure ok).elim
  · exact fun ok => (failure ok).elim
  · exact fun _ ok => (failure ok).elim
  · rw [beforeShape, afterShape, destination.1, result.sp]

theorem ExpandCall.failure_execution {base s b prk info length} (c : ExpandCall base s b prk info length)
    (failure : expandStatus b prk info length ≠ 0) :
    ∃ out events, LinkedExecution base s events out ∧ events.length ≤ 35 ∧
      ExpandResult b s out prk info length (fun _ => True) ∧
      events = preflightEvents b s info length ++ frameReturnEvents (routineAddress base expand + 0x1e4#64)
        (localStack s) 192#64 (s.readReg64 .lr) := by
  obtain ⟨out, obs, ran, result⟩ := c.localMemory.failure_execution failure
  exact ⟨out, obs, ran.to_linked (by simp [localBodies]), result⟩

end Crypto.HKDFSHA256.ARM64
