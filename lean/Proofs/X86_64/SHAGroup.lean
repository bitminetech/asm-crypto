import Proofs.X86_64.SHAPrepare

namespace Crypto.X86_64.SHA

open EthLib.Cryptography.Hash.Sha256

def groupStart (g : Fin 16) : List X86.Instr :=
  if starts : 1 ≤ g.val ∧ g.val < 13 then [startInstruction ⟨g.val - 1, by omega⟩] else []

def groupStartOffsets (g : Fin 16) : List Nat :=
  if starts : 1 ≤ g.val ∧ g.val < 13 then [startOffsets.get ⟨g.val - 1, by omega⟩] else []

def groupInstructions (g : Fin 16) : List X86.Instr :=
  groupPrepare g ++ groupMiddle g ++ groupStart g

def groupOffsets (g : Fin 16) : List Nat :=
  groupPrepareOffsets g ++ groupMiddleOffsets g ++ groupStartOffsets g

theorem group_instructions_decode (g : Fin 16) :
    (groupOffsets g).mapM (decodeAt image) = some (groupInstructions g) := by
  fin_cases g <;> decide +kernel

theorem group_start_frame (g : Fin 16) (s : X86.Cpu) (running : s.stopped = false) :
    let out := (groupStart g).foldl (fun cpu instr => X86.step instr cpu) s
    out.stopped = false ∧ out.regs = s.regs ∧ out.mem = s.mem ∧
      ∀ r, (∀ _ : 1 ≤ g.val ∧ g.val < 13, r ≠ scheduleRegister (g.val - 1)) →
        out.getXmm r = s.getXmm r := by
  unfold groupStart
  split
  next h =>
    simp only [List.foldl_cons, List.foldl_nil, startInstruction, sha_register_step _ _ _ _ running]
    exact ⟨running, rfl, rfl, fun r keep => xmm_write_other _ _ _ _ (keep h).symm⟩
  next =>
    exact ⟨running, rfl, rfl, fun _ _ => rfl⟩

theorem group_start_updates (g : Fin 16) (s : X86.Cpu) (block : Vector (BitVec 32) 16)
    (starts : 1 ≤ g.val ∧ g.val < 13) (running : s.stopped = false)
    (old : s.getXmm (scheduleRegister (g.val - 1)) = scheduleGroup block (4 * (g.val - 1)))
    (next : s.getXmm (scheduleRegister (g.val - 1 + 1)) = scheduleGroup block (4 * (g.val - 1) + 4)) :
    ((groupStart g).foldl (fun cpu instr => X86.step instr cpu) s).getXmm
      (scheduleRegister (g.val - 1)) =
      X86.sha256msg1W (scheduleGroup block (4 * (g.val - 1)))
        (Spec.messageWord block (4 * (g.val - 1) + 4)) := by
  unfold groupStart
  rw [dif_pos starts]
  simp only [List.foldl_cons, List.foldl_nil,
    schedule_start_execute ⟨g.val - 1, by omega⟩ s block running old next,
    xmm_after_advance, X86.Cpu.getXmm_setXmm_same]

def fullLane (block : Vector (BitVec 32) 16) (g : Nat) : BitVec 128 :=
  scheduleGroup block (4 * g)

def partialLane (block : Vector (BitVec 32) 16) (g : Nat) : BitVec 128 :=
  X86.sha256msg1W (fullLane block g) (Spec.messageWord block (4 * g + 4))

structure ScheduleInvariant (s : X86.Cpu) (block : Vector (BitVec 32) 16) (g : Nat) : Prop where
  current : 4 ≤ g → g < 16 → s.getXmm (scheduleRegister g) = fullLane block g
  previous : 1 ≤ g → g < 15 → s.getXmm (scheduleRegister (g - 1)) = fullLane block (g - 1)
  partial2 : 2 ≤ g → g < 14 → s.getXmm (scheduleRegister (g - 2)) = partialLane block (g - 2)
  partial3 : 3 ≤ g → g < 15 → s.getXmm (scheduleRegister (g - 3)) = partialLane block (g - 3)

private theorem slot_not_work (n : Nat) :
    scheduleRegister n ≠ .x0 ∧ scheduleRegister n ≠ .x1 ∧
    scheduleRegister n ≠ .x2 ∧ scheduleRegister n ≠ .x7 := by
  unfold scheduleRegister
  have := Nat.mod_lt n (by decide : 0 < 4)
  interval_cases n % 4 <;> decide

private theorem slot_distinct (a b : Nat) (distinct : a % 4 ≠ b % 4) :
    scheduleRegister a ≠ scheduleRegister b := by
  unfold scheduleRegister
  have ha := Nat.mod_lt a (by decide : 0 < 4)
  have hb := Nat.mod_lt b (by decide : 0 < 4)
  interval_cases a % 4 <;> interval_cases b % 4 <;> first | contradiction | decide

private theorem slot_after_cycle (g : Nat) (lo : 3 ≤ g) :
    scheduleRegister (g + 1) = scheduleRegister (g - 3) := by
  unfold scheduleRegister
  rw [show (g + 1) % 4 = (g - 3) % 4 by omega]

def runGroup (g : Fin 16) (s : X86.Cpu) : X86.Cpu :=
  (groupInstructions g).foldl (fun cpu instr => X86.step instr cpu) s

private theorem run_group_as_spans (g : Fin 16) (s : X86.Cpu) :
    runGroup g s = (groupStart g).foldl (fun cpu instr => X86.step instr cpu)
      ((groupMiddle g).foldl (fun cpu instr => X86.step instr cpu)
        ((groupPrepare g).foldl (fun cpu instr => X86.step instr cpu) s)) := by
  simp only [runGroup, groupInstructions, List.foldl_append]

/-- The three contiguous spans form one SHA-NI round group. The pipeline
invariant accounts for the future group completed by MSG2 and the nearer
group whose recurrence is begun by MSG1. -/
theorem group_advances_schedule (g : Fin 16) (s : X86.Cpu) (block : Vector (BitVec 32) 16)
    (running : s.stopped = false) (inv : ScheduleInvariant s block g.val)
    (aligned : X86.aligned16 (s.regs.get .rax + (BitVec.ofNat 64 (16 * g.val) - 128)) = true)
    (constant : s.readMem128 (s.regs.get .rax + (BitVec.ofNat 64 (16 * g.val) - 128)) = keyGroup g)
    (message : g.val < 4 →
      X86.vshufbApply (s.readMem128 (s.regs.get .rdx + BitVec.ofNat 64 (16 * g.val))) (s.getXmm .x8) =
        fullLane block g.val) :
    ScheduleInvariant (runGroup g s) block (g.val + 1) := by
  let go := fun (cpu : X86.Cpu) instr => X86.step instr cpu
  let p := (groupPrepare g).foldl go s
  let m := (groupMiddle g).foldl go p
  let t := (groupStart g).foldl go m
  have hp := prepare_group_execute g s block running aligned constant message (fun lo => inv.current lo g.isLt)
  have hm := group_middle_frame g p hp.1
  have ht := group_start_frame g m hm.1
  have prepKeep (n : Nat) (nd : n % 4 ≠ g.val % 4) : p.getXmm (scheduleRegister n) = s.getXmm (scheduleRegister n) :=
    hp.2.2.2.2.2 _ (slot_not_work n).1 (fun _ => slot_distinct _ _ nd.symm)
  have middleKeep (n : Nat) (nd : ∀ _ : 3 ≤ g.val ∧ g.val < 15, n % 4 ≠ (g.val - 3) % 4) :
      m.getXmm (scheduleRegister n) = p.getXmm (scheduleRegister n) := by
    obtain ⟨no0,no1,no2,no7⟩ := slot_not_work n
    exact hm.2.2.2 _ no0 no1 no2 no7 (fun hi => slot_distinct _ _ (nd hi))
  have startKeep (n : Nat) (nd : ∀ _ : 1 ≤ g.val ∧ g.val < 13, n % 4 ≠ (g.val - 1) % 4) :
      t.getXmm (scheduleRegister n) = m.getXmm (scheduleRegister n) :=
    ht.2.2.2 _ (fun hi => slot_distinct _ _ (nd hi))
  rw [run_group_as_spans]
  change ScheduleInvariant t block (g.val + 1)
  constructor
  · intro lo hi
    have span : 3 ≤ g.val ∧ g.val < 15 := by omega
    rw [slot_after_cycle _ span.1, startKeep _ (by omega)]
    have current : p.getXmm (scheduleRegister g.val) = fullLane block g.val := hp.2.2.2.2.1
    have previous : p.getXmm (scheduleRegister (g.val - 1)) = fullLane block (g.val - 1) := by
      rw [prepKeep _ (by omega)]
      exact inv.previous (by omega) span.2
    have finished := group_middle_finishes_schedule g p block span hp.1
      ((prepKeep _ (by omega)).trans (inv.partial3 span.1 span.2))
    have eqPrev : g.val - 3 + 2 = g.val - 1 := by omega
    have eqCurr : g.val - 3 + 3 = g.val := by omega
    have finished := finished
      (by simpa only [eqPrev, fullLane, show 4 * (g.val - 3) + 8 = 4 * (g.val - 1) by omega] using previous)
      (by simpa only [eqCurr, fullLane, show 4 * (g.val - 3) + 12 = 4 * g.val by omega] using current)
    simpa only [fullLane, show 4 * (g.val - 3) + 16 = 4 * (g.val + 1) by omega] using finished
  · intro lo hi
    rw [show g.val + 1 - 1 = g.val by omega, startKeep _ (by omega), middleKeep _ (by omega)]
    exact hp.2.2.2.2.1
  · intro lo hi
    have span : 1 ≤ g.val ∧ g.val < 13 := by omega
    rw [show g.val + 1 - 2 = g.val - 1 by omega]
    apply group_start_updates g m block span hm.1
    · rw [middleKeep _ (by omega), prepKeep _ (by omega)]
      exact inv.previous span.1 (by omega)
    · rw [show g.val - 1 + 1 = g.val by omega, middleKeep _ (by omega)]
      simpa only [fullLane, show 4 * (g.val - 1) + 4 = 4 * g.val by omega] using hp.2.2.2.2.1
  · intro lo hi
    rw [show g.val + 1 - 3 = g.val - 2 by omega,
      startKeep _ (by omega), middleKeep _ (by omega), prepKeep _ (by omega)]
    exact inv.partial2 (by omega) (by omega)

private theorem working_not_slot (r : X86.XmmReg)
    (work : r = .x1 ∨ r = .x2 ∨ r = .x8 ∨ r = .x9 ∨ r = .x10) :
    ∀ n, r ≠ scheduleRegister n := by
  intro n
  unfold scheduleRegister
  have := Nat.mod_lt n (by decide : 0 < 4)
  rcases work with rfl | rfl | rfl | rfl | rfl <;> interval_cases n % 4 <;> decide

structure RunningGroup (original s : X86.Cpu) : Prop where
  live : s.stopped = false
  regs : s.regs = original.regs
  mem : s.mem = original.mem
  mask : s.getXmm .x8 = original.getXmm .x8
  savedABEF : s.getXmm .x9 = original.getXmm .x9
  savedCDGH : s.getXmm .x10 = original.getXmm .x10

private theorem rounds_next (block : Vector (BitVec 32) 16) (initial : Spec.State) (g : Nat) :
    let start := 4 * g
    let round := fun s i => Spec.step s (K[i]!).toBitVec (Spec.messageWord block i)
    Spec.rounds block initial (4 * (g + 1)) =
      round (round (round (round (Spec.rounds block initial start) start) (start + 1))
        (start + 2)) (start + 3) := by
  rw [show 4 * (g + 1) = 4 * g + 1 + 1 + 1 + 1 by omega]
  rfl

/-- One complete decoded SHA-NI group advances the pinned round count by
four and preserves the loaded block, constants, shuffle mask and saved state. -/
theorem group_executes_rounds (g : Fin 16) (s : X86.Cpu) (block : Vector (BitVec 32) 16)
    (initial : Spec.State) (running : s.stopped = false) (inv : ScheduleInvariant s block g.val)
    (work1 : s.getXmm .x1 = abef (Spec.rounds block initial (4 * g.val)))
    (work2 : s.getXmm .x2 = cdgh (Spec.rounds block initial (4 * g.val)))
    (aligned : X86.aligned16 (s.regs.get .rax + (BitVec.ofNat 64 (16 * g.val) - 128)) = true)
    (constant : s.readMem128 (s.regs.get .rax + (BitVec.ofNat 64 (16 * g.val) - 128)) = keyGroup g)
    (message : g.val < 4 →
      X86.vshufbApply (s.readMem128 (s.regs.get .rdx + BitVec.ofNat 64 (16 * g.val))) (s.getXmm .x8) =
        fullLane block g.val) :
    let out := runGroup g s
    RunningGroup s out ∧
      out.getXmm .x1 = abef (Spec.rounds block initial (4 * (g.val + 1))) ∧
      out.getXmm .x2 = cdgh (Spec.rounds block initial (4 * (g.val + 1))) := by
  let go := fun (cpu : X86.Cpu) instr => X86.step instr cpu
  let p := (groupPrepare g).foldl go s
  let m := (groupMiddle g).foldl go p
  let t := (groupStart g).foldl go m
  have hp := prepare_group_execute g s block running aligned constant message (fun lo => inv.current lo g.isLt)
  have hm := group_middle_frame g p hp.1
  have ht := group_start_frame g m hm.1
  have no1 : ∀ n, X86.XmmReg.x1 ≠ scheduleRegister n := working_not_slot _ (by simp)
  have no2 : ∀ n, X86.XmmReg.x2 ≠ scheduleRegister n := working_not_slot _ (by simp)
  have preserve (r : X86.XmmReg) (work : r = .x8 ∨ r = .x9 ∨ r = .x10) :
      t.getXmm r = s.getXmm r := by
    have distinct : ∀ n, r ≠ scheduleRegister n := working_not_slot _ (Or.inr (Or.inr work))
    have no0 : r ≠ .x0 := by rcases work with rfl | rfl | rfl <;> decide
    have no1 : r ≠ .x1 := by rcases work with rfl | rfl | rfl <;> decide
    have no2 : r ≠ .x2 := by rcases work with rfl | rfl | rfl <;> decide
    have no7 : r ≠ .x7 := by rcases work with rfl | rfl | rfl <;> decide
    exact (ht.2.2.2 r (fun _ => distinct _)).trans
      ((hm.2.2.2 r no0 no1 no2 no7 (fun _ => distinct _)).trans
        (hp.2.2.2.2.2 r no0 (fun _ => (distinct _).symm)))
  have key := hp.2.2.2.1
  simp only [keyGroup, scheduleGroup, paddd_pack] at key
  have pairs := group_middle_execute g p _ _ _ _ _ _ _ _ _ hp.1 key
    ((hp.2.2.2.2.2 .x1 (by decide) (fun _ => (no1 _).symm)).trans work1)
    ((hp.2.2.2.2.2 .x2 (by decide) (fun _ => (no2 _).symm)).trans work2)
  change RunningGroup s (runGroup g s) ∧ _ ∧ _
  rw [run_group_as_spans]
  change RunningGroup s t ∧ _ ∧ _
  refine ⟨⟨ht.1, ht.2.1.trans (hm.2.1.trans hp.2.2.1), ht.2.2.1.trans (hm.2.2.1.trans hp.2.1),
    preserve .x8 (by simp), preserve .x9 (by simp), preserve .x10 (by simp)⟩, ?_, ?_⟩
  · rw [ht.2.2.2 .x1 (fun _ => no1 _), rounds_next]
    exact pairs.2.1
  · rw [ht.2.2.2 .x2 (fun _ => no2 _), rounds_next]
    exact pairs.2.2

end Crypto.X86_64.SHA
