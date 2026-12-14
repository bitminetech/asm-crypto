import Proofs.AES128CTR.RISCV64ScheduleLoop
import Proofs.AES128CTR.RISCV64SubWordReplay

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.Poly1305.RISCV64 (PublicFlow)

private def scheduleEntryCode : List Op := scheduleLoad ++ scheduleCopy ++ (scheduleMode ++ [scheduleCall])

set_option maxRecDepth 8192 in
theorem schedule_fragments_checked :
    checkFragment .expand 0xb8 [scheduleReset] = true ∧
      checkFragment .expand 0xba scheduleEntryCode = true ∧
      checkFragment .expand 0xfa scheduleLatch = true := by
  decide +kernel

private theorem load_data (s : CPU)
    (low : (Access.read (scheduleSource s) .double).permitted s.mem = true)
    (high : (Access.read (scheduleSource s + 8#64) .double).permitted s.mem = true) : DataGrants scheduleLoad s := by
  let indexed := (s.advance 4).put 5#5 (s.reg 19#5 <<< 4)
  let pointers := (indexed.advance 2).put 5#5 (indexed.reg 5#5 + indexed.reg 2#5)
  let first := (pointers.advance 4).put 6#5 (pointers.mem.read64 (pointers.reg 5#5 + 0#64))
  have addr : pointers.reg 5#5 = scheduleSource s := by
    simp (config := {decide := true}) [pointers, indexed, Crypto.RISCV64.reg_put, scheduleSource, BitVec.add_comm]
  have stable : first.reg 5#5 = pointers.reg 5#5 := by
    simp (config := {decide := true}) [first, Crypto.RISCV64.reg_put]
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl, True.intro⟩
  · change ([Access.read (pointers.reg 5#5 + 0#64) .double]).all (Access.permitted s.mem) = true
    simpa only [List.all_cons, List.all_nil, Bool.and_true, addr, BitVec.add_zero] using low
  · change ([Access.read (first.reg 5#5 + 8#64) .double]).all (Access.permitted s.mem) = true
    simpa only [List.all_cons, List.all_nil, Bool.and_true, stable, addr] using high

private theorem entry_code (s : CPU) : runDecoded scheduleEntryCode s = enterScheduleSlot s := by
  unfold scheduleEntryCode
  rw [run_append, run_append, run_append]
  rfl

structure ScheduleRoundPermissions (base : BitVec 64) (s : CPU) : Prop where
  low : (Access.read (scheduleSource s) .double).permitted s.mem = true
  high : (Access.read (scheduleSource s + 8#64) .double).permitted s.mem = true
  slotRead : ∀ i : Fin 8, (Access.read (mixLaneAddress (scheduleSlot s) i) .double).permitted s.mem = true
  slotWrite : ∀ i : Fin 8, (Access.write (mixLaneAddress (scheduleSlot s) i) .double).permitted s.mem = true
  stackRead : ∀ i : Fin 2, (Access.read (leafStack s + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true
  stackWrite : ∀ i : Fin 2, (Access.write (leafStack s + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true
  direction : (Access.read (bitsliceDirectionAddress base false) .double).permitted s.mem = true

attribute [local irreducible] runDecoded enterScheduleSlot executeBitslice

set_option maxRecDepth 8192 in
private theorem entry_data {base} (s : CPU) (perms : ScheduleRoundPermissions base s) : DataGrants scheduleEntryCode s := by
  unfold scheduleEntryCode
  rw [data_grants_append, data_grants_append]
  refine ⟨⟨load_data s perms.low perms.high, ?_⟩, DataGrants.no_memory _ _ (by decide +kernel)⟩
  apply DataGrants.of_plane_words _ _ 10#5 0 true (FixedOperands.of_check (by decide +kernel)) (by decide +kernel)
  intro i
  obtain ⟨_, _, pointer, mem, _, _⟩ := stage_schedule_load_effect s
  simp only [DataOperand.access, if_true, Nat.zero_add, pointer, mem]
  exact perms.slotWrite i

private def scheduleRoundEvents (s : CPU) : List (List Access) :=
  (observations scheduleEntryCode s ++ bitsliceEvents (enterScheduleSlot s)) ++
    observations scheduleLatch (executeBitslice (enterScheduleSlot s))

def scheduleEvents (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n + 1 => scheduleEvents s n ++ scheduleRoundEvents (runScheduleRounds s n)

set_option maxRecDepth 8192 in
private theorem schedule_round_native (base : BitVec 64) (s : CPU) (pc : s.pc = expandPC base 0xba)
    (aligned : base.toNat % 2 = 0) (apart : ScheduleBitsliceAccess s)
    (perms : ScheduleRoundPermissions base s) (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (scheduleRoundEvents s) (executeScheduleRound s) ∧
      (scheduleRoundEvents s).length ≤ 20 + bitsliceInstructions.length := by
  let ready := enterScheduleSlot s
  let packed := executeBitslice ready
  have opened := fragment_observed schedule_fragments_checked.2.1
    (pc.trans (expand_at base _)) code entry (entry_data s perms)
  rw [entry_code] at opened
  obtain ⟨pointer, direction, link, cursor, _, kept⟩ := schedule_call_effect base s pc
  have stack : ready.reg 2#5 = s.reg 2#5 := kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have grants : BitslicePermissions ready := by
    constructor
    · intro i; rw [leafStack, stack]; exact opened.permitted_after _ (perms.stackRead i)
    · intro i; rw [leafStack, stack]; exact opened.permitted_after _ (perms.stackWrite i)
    · intro i; rw [laneAddress, pointer]; exact opened.permitted_after _ (perms.slotRead i)
    · rw [direction]; exact opened.permitted_after _ perms.direction
    · intro i; rw [laneAddress, pointer]; exact opened.permitted_after _ (perms.slotWrite i)
  obtain ⟨packedRun, midSize⟩ := bitslice_native_observed base ready cursor grants (opened.keeps_code code) (opened.keeps_exec entry)
  have before := opened.append packedRun
  have atLatch : packed.pc = expandPC base 0xfa := by
    rw [show packed.pc = _ from (bitslice_leaf_effect ready apart.apart).2.1, link]
    exact Crypto.HMACSHA256.RISCV64.aligned_link _ (expand_return_even base _ aligned (by decide))
  have done := fragment_observed schedule_fragments_checked.2.2 (atLatch.trans (expand_at base _))
    (before.keeps_code code) (before.keeps_exec entry) (DataGrants.no_memory _ _ (by decide +kernel))
  refine ⟨before.append done, ?_⟩
  simp only [scheduleRoundEvents, List.length_append, observations_length,
    show scheduleEntryCode.length = 17 by decide +kernel, show scheduleLatch.length = 3 by decide +kernel]
  change 17 + (bitsliceEvents ready).length + 3 ≤ _
  omega

structure SchedulePermissions (base : BitVec 64) (s : CPU) : Prop where
  raw : ∀ (n : Fin 11) (w : Fin 2),
    (Access.read (s.reg 2#5 + BitVec.ofNat 64 (16 * n.val + 8 * w.val)) .double).permitted s.mem = true
  read : ∀ (n : Fin 11) (i : Fin 8), (Access.read (mixLaneAddress (expandedSlotAddress s n) i) .double).permitted s.mem = true
  write : ∀ (n : Fin 11) (i : Fin 8), (Access.write (mixLaneAddress (expandedSlotAddress s n) i) .double).permitted s.mem = true
  stackRead : ∀ w : Fin 2, (Access.read (leafStack s + BitVec.ofNat 64 (8 * w.val)) .double).permitted s.mem = true
  stackWrite : ∀ w : Fin 2, (Access.write (leafStack s + BitVec.ofNat 64 (8 * w.val)) .double).permitted s.mem = true
  direction : (Access.read (bitsliceDirectionAddress base false) .double).permitted s.mem = true

attribute [local irreducible] executeScheduleRound

set_option maxRecDepth 8192 in
theorem schedule_loop_observed (base : BitVec 64) (s : CPU) (pc : s.pc = expandPC base 0xba) (aligned : base.toNat % 2 = 0)
    (index : s.reg 19#5 = 0#64) (slots : ∀ i : Fin 11, ScheduleBitsliceAccess (runScheduleRounds s i.val))
    (apart : ScheduleDisjoint s) (perms : SchedulePermissions base s) (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s)
    (n : Nat) (bound : n ≤ 11) :
    CtrNativeRun base s (scheduleEvents s n) (runScheduleRounds s n) ∧ (scheduleEvents s n).length ≤ (20 + bitsliceInstructions.length) * n := by
  induction n with
  | zero => exact ⟨.nil s, Nat.le_refl 0⟩
  | succ n ih =>
    let i : Fin 11 := ⟨n, by omega⟩
    let prior := runScheduleRounds s n
    obtain ⟨front, headSize⟩ := ih (by omega)
    have effect := schedule_loop_effect base s n (by omega) pc aligned index slots apart
    have atRound : prior.pc = expandPC base 0xba := by rw [effect.pc, if_pos (by omega : n < 11)]
    obtain ⟨target, source⟩ := schedule_slot_index prior i effect.index
    rw [effect.baseKey] at target
    rw [effect.stack] at source
    have grants : ScheduleRoundPermissions base prior := by
      constructor
      · rw [source]
        exact front.permitted_after _ (perms.raw i 0)
      · rw [source, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact front.permitted_after _ (perms.raw i 1)
      · intro j; rw [target]; exact front.permitted_after _ (perms.read i j)
      · intro j; rw [target]; exact front.permitted_after _ (perms.write i j)
      · intro j; rw [leafStack, effect.stack]; exact front.permitted_after _ (perms.stackRead j)
      · intro j; rw [leafStack, effect.stack]; exact front.permitted_after _ (perms.stackWrite j)
      · exact front.permitted_after _ perms.direction
    obtain ⟨back, tailSize⟩ := schedule_round_native base prior atRound aligned (slots i) grants
      (front.keeps_code code) (front.keeps_exec entry)
    refine ⟨front.append back, ?_⟩
    rw [scheduleEvents, List.length_append, Nat.mul_succ]
    change (scheduleEvents s n).length + (scheduleRoundEvents prior).length ≤ _
    omega

theorem schedule_loop_native (base : BitVec 64) (s : CPU) (pc : s.pc = expandPC base 0xba) (aligned : base.toNat % 2 = 0)
    (index : s.reg 19#5 = 0#64) (slots : ∀ i : Fin 11, ScheduleBitsliceAccess (runScheduleRounds s i.val))
    (apart : ScheduleDisjoint s) (perms : SchedulePermissions base s) (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s)
    (n : Nat) (bound : n ≤ 11) :
    ∃ events, CtrNativeRun base s events (runScheduleRounds s n) ∧ events.length ≤ (20 + bitsliceInstructions.length) * n :=
  ⟨_, schedule_loop_observed base s pc aligned index slots apart perms code entry n bound⟩

def schedulePublicRegisters : List Reg := [0#5, 2#5, 18#5, 19#5]

set_option maxRecDepth 8192 in
private theorem schedule_round_public (base : BitVec 64) {s t : CPU} (i : Fin 11)
    (same : PublicFlow schedulePublicRegisters s t) (pc : s.pc = expandPC base 0xba) (aligned : base.toNat % 2 = 0)
    (index : s.reg 19#5 = BitVec.ofNat 64 i.val)
    (a : ScheduleBitsliceAccess s) (b : ScheduleBitsliceAccess t) :
    scheduleRoundEvents s = scheduleRoundEvents t ∧ PublicFlow schedulePublicRegisters (executeScheduleRound s) (executeScheduleRound t) := by
  let left := enterScheduleSlot s
  let right := enterScheduleSlot t
  have pcT := same.pc.symm.trans pc
  have start := public_fragment (ops := scheduleEntryCode) (selected := []) (by decide +kernel) same
  obtain ⟨ptrS, modeS, linkS, entryS, _, keptS⟩ := schedule_call_effect base s pc
  obtain ⟨ptrT, modeT, linkT, entryT, _, keptT⟩ := schedule_call_effect base t pcT
  have stack := same.regs 2#5 (by simp [schedulePublicRegisters])
  have key := same.regs 18#5 (by simp [schedulePublicRegisters])
  have counter := same.regs 19#5 (by simp [schedulePublicRegisters])
  have setup : PublicFlow bitslicePublicRegs left right := by
    refine ⟨entryS.trans entryT.symm, ?_⟩
    intro r member
    simp only [bitslicePublicRegs, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · rw [linkS, linkT]
    · rw [keptS 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          keptT 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact stack
    · rw [ptrS, ptrT, scheduleSlot, scheduleSlot, key, counter]
    · rw [modeS, modeT]
  have packed := bitslice_public_trace setup (by
    dsimp only
    rw [bitslice_entered_direction _ a.apart, bitslice_entered_direction _ b.apart]
    exact a.direction.trans b.direction.symm)
  have exitS := (bitslice_leaf_effect left a.apart).2.1
  have exitT := (bitslice_leaf_effect right b.apart).2.1
  have saved (u v : CPU) (keep : u.reg 19#5 = v.reg 19#5) :
      (executeBitslice u).reg 19#5 = v.reg 19#5 :=
    (bitslice_keeps_saved_reg u _ (Or.inr (Or.inl rfl))).trans keep
  have atLatch : PublicFlow [0#5, 19#5] (executeBitslice left) (executeBitslice right) := by
    refine ⟨exitS.trans ((congrArg (· &&& 0xfffffffffffffffe#64) (linkS.trans linkT.symm)).trans exitT.symm), ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact (saved left s (keptS _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans
        (counter.trans (saved right t (keptT _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).symm)
  have tail := (public_fragment (ops := scheduleLatch) (selected := []) (by decide +kernel) atLatch).1
  have outS := schedule_round_effect base s i aligned pc index a
  have outT := schedule_round_effect base t i aligned pcT (counter.symm.trans index) b
  refine ⟨congrArg₂ List.append (congrArg₂ List.append start.1 packed) tail, outS.pc.trans outT.pc.symm, ?_⟩
  intro r member
  simp only [schedulePublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact outS.stack.trans (stack.trans outT.stack.symm)
  · exact outS.schedule.trans (key.trans outT.schedule.symm)
  · exact outS.index.trans outT.index.symm

set_option maxRecDepth 8192 in
theorem schedule_public_trace (base : BitVec 64) {s t : CPU} (same : PublicFlow schedulePublicRegisters s t)
    (pc : s.pc = expandPC base 0xba) (aligned : base.toNat % 2 = 0) (index : s.reg 19#5 = 0#64)
    (slotsS : ∀ i : Fin 11, ScheduleBitsliceAccess (runScheduleRounds s i.val))
    (slotsT : ∀ i : Fin 11, ScheduleBitsliceAccess (runScheduleRounds t i.val))
    (apart : ScheduleDisjoint s) (n : Nat) (bound : n ≤ 11) :
    scheduleEvents s n = scheduleEvents t n ∧ PublicFlow schedulePublicRegisters (runScheduleRounds s n) (runScheduleRounds t n) := by
  induction n with
  | zero => exact ⟨rfl, same⟩
  | succ n ih =>
    let i : Fin 11 := ⟨n, by omega⟩
    have before := ih (by omega)
    have progress := schedule_loop_effect base s n (by omega) pc aligned index slotsS apart
    have position : (runScheduleRounds s n).pc = expandPC base 0xba := by rw [progress.pc, if_pos (by omega : n < 11)]
    have next := schedule_round_public base i before.2 position aligned progress.index (slotsS i) (slotsT i)
    exact ⟨congrArg₂ List.append before.1 next.1, next.2⟩

end Crypto.AES128CTR.RISCV64
