import Proofs.X86_64.SHASchedule

namespace Crypto.X86_64.SHA

open EthLib.Cryptography.Hash.Sha256
open Crypto.Reference.WordModel (Word)

def unpackKeyHigh : X86.Instr := ⟨.vbin .unpckhq .x0 .x0, 4⟩

def groupMiddle (g : Fin 16) : List X86.Instr :=
  [firstRounds] ++
    (if finish : 3 ≤ g.val ∧ g.val < 15 then finishInstructions ⟨g.val - 3, by omega⟩ else []) ++
    [unpackKeyHigh, secondRounds]

def groupMiddleOffsets (g : Fin 16) : List Nat :=
  [firstRoundOffsets.get g] ++
    (if finish : 3 ≤ g.val ∧ g.val < 15 then scheduleFinishInstructionOffsets ⟨g.val - 3, by omega⟩ else []) ++
    [(secondRoundOffsets.get g) - 4, secondRoundOffsets.get g]

theorem group_middle_decodes (g : Fin 16) :
    (groupMiddleOffsets g).mapM (decodeAt image) = some (groupMiddle g) := by
  fin_cases g <;> decide +kernel

private theorem unpack_key_step (s : X86.Cpu) (running : s.stopped = false) :
    X86.step unpackKeyHigh s =
      (s.setXmm .x0 (X86.vbinApply .unpckhq (s.getXmm .x0) (s.getXmm .x0))).advance 4 := by
  unfold unpackKeyHigh X86.step
  rw [running]
  change (s.withSimd 0 (fun s => (s.setXmm .x0 (X86.vbinApply .unpckhq
    (s.getXmm .x0) (s.getXmm .x0))).advance 4)) = _
  exact X86.Cpu.withSimd_zero s _

private theorem finish_keeps_work_register (g : Fin 12) (s : X86.Cpu) (r : X86.XmmReg)
    (working : r = .x0 ∨ r = .x1 ∨ r = .x2) (running : s.stopped = false) :
    let out := (finishInstructions g).foldl (fun cpu instr => X86.step instr cpu) s
    out.getXmm r = s.getXmm r := by
  have tmp : X86.XmmReg.x7 ≠ r := by
    rcases working with rfl | rfl | rfl <;> decide
  have dest : scheduleRegister g.val ≠ r := by
    rcases working with rfl | rfl | rfl <;> fin_cases g <;> decide +kernel
  simp only [finishInstructions, List.foldl_cons, List.foldl_nil, mov_register_step _ _ _ running,
    align_register_step, add_register_step, sha_register_step, live_write_advance, running,
    xmm_after_advance, xmm_write_other _ _ _ _ tmp, xmm_write_other _ _ _ _ dest]

private theorem finish_stays_running (g : Fin 12) (s : X86.Cpu) (running : s.stopped = false) :
    ((finishInstructions g).foldl (fun cpu instr => X86.step instr cpu) s).stopped = false := by
  simp only [finishInstructions, List.foldl_cons, List.foldl_nil, mov_register_step _ _ _ running,
    align_register_step, add_register_step, sha_register_step, live_write_advance, running]

private def groupSchedule (g : Fin 16) : List X86.Instr :=
  if finish : 3 ≤ g.val ∧ g.val < 15 then finishInstructions ⟨g.val - 3, by omega⟩ else []

private theorem run_group_schedule_work (g : Fin 16) (s : X86.Cpu) (r : X86.XmmReg)
    (working : r = .x0 ∨ r = .x1 ∨ r = .x2) (running : s.stopped = false) :
    ((groupSchedule g).foldl (fun cpu instr => X86.step instr cpu) s).getXmm r = s.getXmm r := by
  unfold groupSchedule
  split
  · exact finish_keeps_work_register _ s r working running
  · rfl

private theorem run_group_schedule_running (g : Fin 16) (s : X86.Cpu) (running : s.stopped = false) :
    ((groupSchedule g).foldl (fun cpu instr => X86.step instr cpu) s).stopped = false := by
  unfold groupSchedule
  split
  · exact finish_stays_running _ _ running
  · exact running

/-- Both round-pair instructions of each recorded group compute four pinned
rounds, including the scheduled instructions between the two pairs. -/
theorem group_middle_execute (g : Fin 16) (s : X86.Cpu) (ref : Spec.State)
    (k0 k1 k2 k3 w0 w1 w2 w3 : Word)
    (running : s.stopped = false)
    (x0 : s.getXmm .x0 = X86.shaPack (k3 + w3) (k2 + w2) (k1 + w1) (k0 + w0))
    (x1 : s.getXmm .x1 = abef ref) (x2 : s.getXmm .x2 = cdgh ref) :
    let out := (groupMiddle g).foldl (fun cpu instr => X86.step instr cpu) s
    let result := Spec.step (Spec.step (Spec.step (Spec.step ref k0 w0) k1 w1) k2 w2) k3 w3
    out.stopped = false ∧ out.getXmm .x1 = abef result ∧ out.getXmm .x2 = cdgh result := by
  let ref2 := Spec.step (Spec.step ref k0 w0) k1 w1
  let current := (s.setXmm .x2 (abef ref2)).advance 4
  let mid := (groupSchedule g).foldl (fun cpu instr => X86.step instr cpu) current
  have first : X86.step firstRounds s = current :=
    first_rounds_execute s ref k0 k1 w0 w1 (k2 + w2) (k3 + w3) running x1 x2 x0
  have active : current.stopped = false := running
  have live : mid.stopped = false := run_group_schedule_running g current active
  have m0 : mid.getXmm .x0 = s.getXmm .x0 :=
    (run_group_schedule_work g current .x0 (Or.inl rfl) active).trans
      (xmm_write_other _ _ _ _ (by decide : X86.XmmReg.x2 ≠ .x0))
  have m1 : mid.getXmm .x1 = cdgh ref2 :=
    (run_group_schedule_work g current .x1 (Or.inr (Or.inl rfl)) active).trans
      ((xmm_write_other _ _ _ _ (by decide : X86.XmmReg.x2 ≠ .x1)).trans
        (x1.trans (sha256rnds2 ref k0 k1 w0 w1).2))
  have m2 : mid.getXmm .x2 = abef ref2 :=
    (run_group_schedule_work g current .x2 (Or.inr (Or.inr rfl)) active).trans (by
      change ((s.setXmm .x2 (abef ref2)).advance 4).getXmm .x2 = _
      rw [xmm_after_advance, X86.Cpu.getXmm_setXmm_same])
  let finalKey := X86.shaPack (k3 + w3) (k2 + w2) (k3 + w3) (k2 + w2)
  let keyed := (mid.setXmm .x0 finalKey).advance 4
  have unpacked : X86.step unpackKeyHigh mid = keyed := by
    rw [unpack_key_step _ live, m0, x0, unpckhq_same]
  have k0eq : keyed.getXmm .x0 = finalKey := by
    change ((mid.setXmm .x0 finalKey).advance 4).getXmm .x0 = _
    rw [xmm_after_advance, X86.Cpu.getXmm_setXmm_same]
  have k1eq : keyed.getXmm .x1 = cdgh ref2 := (xmm_write_other _ _ _ _ (by decide)).trans m1
  have k2eq : keyed.getXmm .x2 = abef ref2 := (xmm_write_other _ _ _ _ (by decide)).trans m2
  have last := second_rounds_execute keyed ref2 k2 k3 w2 w3 (k2 + w2) (k3 + w3)
    live k2eq k1eq k0eq
  have code : groupMiddle g = [firstRounds] ++ groupSchedule g ++ [unpackKeyHigh, secondRounds] := rfl
  rw [code, List.foldl_append, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, first]
  change (let out := X86.step secondRounds (X86.step unpackKeyHigh mid)
          let result := Spec.step (Spec.step ref2 k2 w2) k3 w3
          out.stopped = false ∧ out.getXmm .x1 = abef result ∧ out.getXmm .x2 = cdgh result)
  rw [unpacked, last]
  refine ⟨live, ?_, ?_⟩
  · rw [xmm_after_advance, X86.Cpu.getXmm_setXmm_same]
  · rw [xmm_after_advance, xmm_write_other _ _ _ _ (by decide : X86.XmmReg.x1 ≠ .x2), k2eq]
    exact (sha256rnds2 ref2 k2 k3 w2 w3).2

/-- The schedule span writes only the designated message slot and scratch XMM7. -/
theorem group_schedule_frame (g : Fin 16) (s : X86.Cpu) (running : s.stopped = false) :
    let out := (groupSchedule g).foldl (fun cpu instr => X86.step instr cpu) s
    out.stopped = false ∧ out.regs = s.regs ∧ out.mem = s.mem ∧
      ∀ r, r ≠ .x7 →
        (∀ _ : 3 ≤ g.val ∧ g.val < 15, r ≠ scheduleRegister (g.val - 3)) →
        out.getXmm r = s.getXmm r := by
  unfold groupSchedule
  split
  next h =>
    have hf := schedule_finish_frame ⟨g.val - 3, by omega⟩ s running
    exact ⟨hf.1, hf.2.1, hf.2.2.1, fun r tmp slot => hf.2.2.2 r tmp (slot h)⟩
  next =>
    exact ⟨running, rfl, rfl, fun _ _ _ => rfl⟩

/-- When its schedule span is present, the group leaves the next four
pinned schedule words in the cyclic slot from three groups earlier. -/
theorem group_middle_finishes_schedule (g : Fin 16) (s : X86.Cpu)
    (block : Vector Word 16) (inRange : 3 ≤ g.val ∧ g.val < 15)
    (running : s.stopped = false)
    (started : s.getXmm (scheduleRegister (g.val - 3)) =
      X86.sha256msg1W (scheduleGroup block (4 * (g.val - 3)))
        (Spec.messageWord block (4 * (g.val - 3) + 4)))
    (previous : s.getXmm (scheduleRegister (g.val - 3 + 2)) =
      scheduleGroup block (4 * (g.val - 3) + 8))
    (current : s.getXmm (scheduleRegister (g.val - 3 + 3)) =
      scheduleGroup block (4 * (g.val - 3) + 12)) :
    ((groupMiddle g).foldl (fun cpu instr => X86.step instr cpu) s).getXmm
      (scheduleRegister (g.val - 3)) = scheduleGroup block (4 * (g.val - 3) + 16) := by
  let i : Fin 12 := ⟨g.val - 3, by omega⟩
  let afterFirst := (s.setXmm .x2 (X86.shaApply .rnds2
    (s.getXmm .x2) (s.getXmm .x1) (s.getXmm .x0))).advance 4
  let afterSchedule := (finishInstructions i).foldl (fun cpu instr => X86.step instr cpu) afterFirst
  have writesFirst : X86.step firstRounds s = afterFirst := sha_register_step _ _ _ _ running
  have firstLive : afterFirst.stopped = false := running
  have slot_unchanged (n : Nat) :
      afterFirst.getXmm (scheduleRegister n) = s.getXmm (scheduleRegister n) := by
    apply xmm_write_other
    unfold scheduleRegister
    have : n % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases n % 4 <;> decide
  have finished := schedule_finish_execute i afterFirst block firstLive
    ((slot_unchanged _).trans started) ((slot_unchanged _).trans previous)
    ((slot_unchanged _).trans current)
  have scheduleLive : afterSchedule.stopped = false := finished.2.2.trans firstLive
  have slotNo0 : X86.XmmReg.x0 ≠ scheduleRegister i.val := by
    unfold scheduleRegister
    have := Nat.mod_lt i.val (by decide : 0 < 4)
    interval_cases i.val % 4 <;> decide
  have slotNo1 : X86.XmmReg.x1 ≠ scheduleRegister i.val := by
    unfold scheduleRegister
    have := Nat.mod_lt i.val (by decide : 0 < 4)
    interval_cases i.val % 4 <;> decide
  have code : groupMiddle g = [firstRounds] ++ finishInstructions i ++
      [unpackKeyHigh, secondRounds] := by
    unfold groupMiddle
    rw [dif_pos inRange]
  rw [code, List.foldl_append, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, writesFirst]
  change (X86.step secondRounds (X86.step unpackKeyHigh afterSchedule)).getXmm _ = _
  rw [unpack_key_step _ scheduleLive]
  rw [show (X86.step secondRounds _).getXmm (scheduleRegister i.val) =
      ((afterSchedule.setXmm .x0 (X86.vbinApply .unpckhq
        (afterSchedule.getXmm .x0) (afterSchedule.getXmm .x0))).advance 4).getXmm
          (scheduleRegister i.val) by
    rw [secondRounds, sha_register_step _ _ _ _ (by exact scheduleLive)]
    exact xmm_write_other _ _ _ _ slotNo1]
  exact (xmm_write_other _ _ _ _ slotNo0).trans finished.1

/-- The round span leaves memory, GPRs and XMM registers outside its
working registers and current schedule update intact. -/
theorem group_middle_frame (g : Fin 16) (s : X86.Cpu) (running : s.stopped = false) :
    let out := (groupMiddle g).foldl (fun cpu instr => X86.step instr cpu) s
    out.stopped = false ∧ out.regs = s.regs ∧ out.mem = s.mem ∧
      ∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x7 →
        (∀ _ : 3 ≤ g.val ∧ g.val < 15, r ≠ scheduleRegister (g.val - 3)) →
        out.getXmm r = s.getXmm r := by
  let afterFirst := (s.setXmm .x2 (X86.shaApply .rnds2
    (s.getXmm .x2) (s.getXmm .x1) (s.getXmm .x0))).advance 4
  let afterSchedule := (groupSchedule g).foldl (fun cpu instr => X86.step instr cpu) afterFirst
  have firstLive : afterFirst.stopped = false := running
  have h := group_schedule_frame g afterFirst firstLive
  have scheduleLive : afterSchedule.stopped = false := h.1
  have code : groupMiddle g = [firstRounds] ++ groupSchedule g ++ [unpackKeyHigh, secondRounds] := rfl
  rw [code, List.foldl_append, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, firstRounds, sha_register_step s _ _ _ running]
  change let out := X86.step secondRounds (X86.step unpackKeyHigh afterSchedule)
         out.stopped = false ∧ out.regs = s.regs ∧ out.mem = s.mem ∧ _
  rw [unpack_key_step _ scheduleLive, secondRounds, sha_register_step _ _ _ _ (by exact scheduleLive)]
  refine ⟨scheduleLive, h.2.1, h.2.2.1, ?_⟩
  intro r key first second scratch slot
  rw [xmm_after_advance, xmm_write_other _ _ _ _ first.symm, xmm_after_advance,
    xmm_write_other _ _ _ _ key.symm, h.2.2.2 r scratch slot]
  rw [xmm_after_advance, xmm_write_other _ _ _ _ second.symm]

end Crypto.X86_64.SHA
