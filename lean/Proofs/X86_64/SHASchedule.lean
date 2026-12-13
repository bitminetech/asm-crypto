import Proofs.X86_64.SHARounds

namespace Crypto.X86_64.SHA

open EthLib.Cryptography.Hash.Sha256

def scheduleRegister (i : Nat) : X86.XmmReg :=
  match i % 4 with
  | 0 => .x3
  | 1 => .x4
  | 2 => .x5
  | _ => .x6

def startOffsets : Vector Nat 12 := #v[
  0x123, 0x147, 0x17d, 0x1a8, 0x1d3, 0x1fe, 0x229, 0x253, 0x27e, 0x2a9, 0x2d4, 0x2ff]

def finishOffsets : Vector Nat 12 := #v[
  0x163, 0x18e, 0x1b9, 0x1e4, 0x20f, 0x239, 0x264, 0x28f, 0x2ba, 0x2e5, 0x310, 0x337]

def startInstruction (i : Fin 12) : X86.Instr :=
  ⟨.vsha .msg1 (scheduleRegister i.val) (scheduleRegister (i.val + 1)), 4⟩

def finishInstructions (i : Fin 12) : List X86.Instr :=
  [⟨.vmov .dqa .x7 (scheduleRegister (i.val + 3)), 4⟩,
    ⟨.valignr .x7 (scheduleRegister (i.val + 2)) 4, 6⟩,
    ⟨.vbin .addd (scheduleRegister i.val) .x7, 4⟩,
    ⟨.vsha .msg2 (scheduleRegister i.val) (scheduleRegister (i.val + 3)), 4⟩]

def scheduleFinishInstructionOffsets (i : Fin 12) : List Nat :=
  let position := finishOffsets.get i
  [position, position + 4, position + 10, position + 14]

theorem schedule_start_decodes (i : Fin 12) :
    decodeAt image (startOffsets.get i) = some (startInstruction i) := by
  fin_cases i <;> decide +kernel

theorem schedule_finish_decodes (i : Fin 12) :
    (scheduleFinishInstructionOffsets i).mapM (decodeAt image) = some (finishInstructions i) := by
  fin_cases i <;> decide +kernel

theorem sha_register_step (s : X86.Cpu) (dst src : X86.XmmReg) (k : X86.ShaKind)
    (running : s.stopped = false) :
    X86.step ⟨.vsha k dst src, 4⟩ s =
      (s.setXmm dst (X86.shaApply k (s.getXmm dst) (s.getXmm src) (s.getXmm .x0))).advance 4 := by
  unfold X86.step
  rw [running]
  rfl

private theorem low_schedule (block : Vector (BitVec 32) 16) (i : Nat) :
    X86.shaD (scheduleGroup block i) 0 = Spec.messageWord block i :=
  (lanes _ _ _ _).1

private theorem high_schedule (block : Vector (BitVec 32) 16) (i : Nat) :
    X86.shaD (scheduleGroup block i) 2 = Spec.messageWord block (i + 2) ∧
    X86.shaD (scheduleGroup block i) 3 = Spec.messageWord block (i + 3) :=
  (lanes _ _ _ _).2.2

/-- The recorded MSG1 instruction starts the recurrence for the fourth group
to follow the original destination, consuming the next group's low word. -/
theorem schedule_start_execute (i : Fin 12) (s : X86.Cpu) (block : Vector (BitVec 32) 16)
    (running : s.stopped = false)
    (old : s.getXmm (scheduleRegister i.val) = scheduleGroup block (4 * i.val))
    (next : s.getXmm (scheduleRegister (i.val + 1)) = scheduleGroup block (4 * i.val + 4)) :
    X86.step (startInstruction i) s =
      (s.setXmm (scheduleRegister i.val)
        (X86.sha256msg1W (scheduleGroup block (4 * i.val))
          (Spec.messageWord block (4 * i.val + 4)))).advance 4 := by
  rw [startInstruction, sha_register_step _ _ _ _ running, X86.shaApply, old, next, low_schedule]

theorem xmm_after_advance (s : X86.Cpu) (n : Nat) (r : X86.XmmReg) :
    (s.advance n).getXmm r = s.getXmm r := rfl

theorem xmm_write_other (s : X86.Cpu) (d r : X86.XmmReg) (v : BitVec 128) (distinct : d ≠ r) :
    (s.setXmm d v).getXmm r = s.getXmm r := X86.Xmms.get_set_ne _ _ _ _ distinct

theorem mov_register_step (s : X86.Cpu) (dst src : X86.XmmReg) (running : s.stopped = false) :
    X86.step ⟨.vmov .dqa dst src, 4⟩ s = (s.setXmm dst (s.getXmm src)).advance 4 := by
  unfold X86.step
  rw [running]
  rfl

theorem align_register_step (s : X86.Cpu) (dst src : X86.XmmReg) (running : s.stopped = false) :
    X86.step ⟨.valignr dst src 4, 6⟩ s =
      (s.setXmm dst (X86.valignrApply (s.getXmm dst) (s.getXmm src) 4)).advance 6 := by
  unfold X86.step
  rw [running]
  rfl

theorem add_register_step (s : X86.Cpu) (dst src : X86.XmmReg) (running : s.stopped = false) :
    X86.step ⟨.vbin .addd dst src, 4⟩ s =
      (s.setXmm dst (X86.vbinApply .addd (s.getXmm dst) (s.getXmm src))).advance 4 := by
  unfold X86.step
  rw [running]
  change (s.withSimd 0 (fun s => (s.setXmm dst (X86.vbinApply .addd
    (s.getXmm dst) (s.getXmm src))).advance 4)) = _
  exact X86.Cpu.withSimd_zero s _

theorem live_write_advance (s : X86.Cpu) (dst : X86.XmmReg) (v : BitVec 128) (n : Nat) :
    ((s.setXmm dst v).advance n).stopped = s.stopped := rfl

private theorem finish_registers (i : Fin 12) :
    .x7 ≠ scheduleRegister i.val ∧ .x7 ≠ scheduleRegister (i.val + 2) ∧
    .x7 ≠ scheduleRegister (i.val + 3) ∧ scheduleRegister i.val ≠ scheduleRegister (i.val + 3) := by
  fin_cases i <;> decide +kernel

/-- The four recorded instructions after MSG1 complete the schedule update
through the pinned ISA, including its intervening alignment and addition. -/
theorem schedule_finish_execute (i : Fin 12) (s : X86.Cpu) (block : Vector (BitVec 32) 16)
    (running : s.stopped = false)
    (started : s.getXmm (scheduleRegister i.val) =
      X86.sha256msg1W (scheduleGroup block (4 * i.val)) (Spec.messageWord block (4 * i.val + 4)))
    (previous : s.getXmm (scheduleRegister (i.val + 2)) = scheduleGroup block (4 * i.val + 8))
    (current : s.getXmm (scheduleRegister (i.val + 3)) = scheduleGroup block (4 * i.val + 12)) :
    let out := (finishInstructions i).foldl (fun cpu instr => X86.step instr cpu) s
    out.getXmm (scheduleRegister i.val) = scheduleGroup block (4 * i.val + 16) ∧
      out.mem = s.mem ∧ out.stopped = s.stopped := by
  rcases finish_registers i with ⟨scratchDest, scratchPrev, scratchCur, destCur⟩
  simp only [finishInstructions, List.foldl_cons, List.foldl_nil, mov_register_step _ _ _ running,
    align_register_step, add_register_step, sha_register_step, live_write_advance, running,
    xmm_after_advance, X86.Cpu.getXmm_setXmm_same, xmm_write_other _ _ _ _ scratchDest,
    xmm_write_other _ _ _ _ scratchPrev, xmm_write_other _ _ _ _ scratchCur,
    xmm_write_other _ _ _ _ destCur, started, previous, current, X86.shaApply]
  obtain ⟨low, high⟩ := high_schedule block (4 * i.val + 12)
  simp only [Nat.add_assoc, Nat.reduceAdd] at low high
  rw [low, high, schedule_group_advance]
  exact ⟨rfl, rfl, True.intro⟩

/-- The schedule-finish sequence changes its own slot and scratch XMM7,
leaving all other register and memory state available to the next round. -/
theorem schedule_finish_frame (i : Fin 12) (s : X86.Cpu) (running : s.stopped = false) :
    let out := (finishInstructions i).foldl (fun cpu instr => X86.step instr cpu) s
    out.stopped = false ∧ out.regs = s.regs ∧ out.mem = s.mem ∧
      ∀ r, r ≠ .x7 → r ≠ scheduleRegister i.val → out.getXmm r = s.getXmm r := by
  simp only [finishInstructions, List.foldl_cons, List.foldl_nil, mov_register_step _ _ _ running,
    align_register_step, add_register_step, sha_register_step, live_write_advance, running,
    X86.Cpu.advance_mem, X86.Cpu.setXmm_mem, X86.Cpu.advance_regs, X86.Cpu.setXmm_regs,
    true_and]
  intro r noScratch noSlot
  simp only [xmm_after_advance, xmm_write_other _ _ _ _ noScratch.symm, xmm_write_other _ _ _ _ noSlot.symm]

end Crypto.X86_64.SHA
