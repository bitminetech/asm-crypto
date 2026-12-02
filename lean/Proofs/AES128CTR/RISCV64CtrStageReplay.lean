import Proofs.AES128CTR.RISCV64CtrCopyReplay
import Proofs.AES128CTR.RISCV64PublicFragment

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.Reference (CTRIncrement)
open Crypto.ChaCha20 (atByte)

private def storeTailCode : List Op := storeCounterWord 22 0 ++ storeCounterWord 23 8

private theorem stage_store_operands :
    storeTailCode.filterMap Op.memoryOperand =
      (List.range 16).map (fun i => ⟨true, 5#5, BitVec.ofNat 64 i, .byte⟩) := by
  decide +kernel

private theorem stage_store_fixed : FixedOperands [5#5] storeTailCode :=
  FixedOperands.of_check (by decide +kernel)

private theorem stage_store_data (s : CPU) (permissions : ∀ i < 16, s.mem.canWrite (atByte (stageAddress s) i) 1 = true) :
    DataGrants storeCounterCode s := by
  let ready := stageAddressCode.step s
  have pointer : ready.reg 5#5 = stageAddress s := by
    change ((s.advance 4).put 5#5 (stageAddress s)).reg 5#5 = _
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, if_true, if_false]
  have mem : ready.mem = s.mem := rfl
  change DataGrants (stageAddressCode :: storeTailCode) s
  refine ⟨rfl, DataGrants.of_fixed_operands storeTailCode ready _ stage_store_fixed ?_⟩
  intro op present operand identified
  have listed : operand ∈ storeTailCode.filterMap Op.memoryOperand := List.mem_filterMap.mpr ⟨op, present, identified⟩
  rw [stage_store_operands] at listed
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp listed
  simp only [DataOperand.access, if_true, Access.permitted, Crypto.RISCV64.Width.bytes, pointer, mem,
    Nat.mod_one, beq_self_eq_true, Bool.true_and]
  exact permissions i (List.mem_range.mp hi)

private def advanceCode (mode : CTRIncrement) : List Op := (incrementCode mode).map Prod.snd

private theorem run_advance (mode : CTRIncrement) (s : CPU) : runDecoded (advanceCode mode) s = runIncrement mode s := by
  simp only [advanceCode, runDecoded, runIncrement, List.foldl_map]

private theorem advance_data (mode : CTRIncrement) (s : CPU) : DataGrants (advanceCode mode) s := by
  cases mode with
  | full => exact ⟨rfl, rfl, rfl, True.intro⟩
  | low32 => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩

private def incrementEvents (s : CPU) : List (List Access) :=
  let ready := ctrIncrementGate.step s
  observations [ctrIncrementGate] s ++
    if s.reg 21#5 = 0#64 then
      observations (advanceCode .full) ready ++ observations [ctrFullJump] (runIncrement .full ready)
    else observations (advanceCode .low32) ready

private def stageStepEvents (s : CPU) : List (List Access) :=
  (observations storeCounterCode s ++ incrementEvents (runDecoded storeCounterCode s)) ++
    observations ctrStageLatch (ctrIncrement (runDecoded storeCounterCode s))

def stageBatchEvents (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n + 1 => stageBatchEvents s n ++ stageStepEvents (ctrStageBatch s n)

set_option maxRecDepth 8192 in
theorem counter_stage_fragments_checked :
    checkFragment .xor 0xc0 storeCounterCode = true ∧
    checkFragment .xor 0x144 [ctrIncrementGate] = true ∧
    checkFragment .xor 0x148 (advanceCode .full) = true ∧
    checkFragment .xor 0x150 [ctrFullJump] = true ∧
    checkFragment .xor 0x152 (advanceCode .low32) = true ∧
    checkFragment .xor 0x166 ctrStageLatch = true := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem ctr_increment_observed (base : BitVec 64) (s : CPU) (pc : s.pc = ctrXorPC base 0x144)
    (loaded : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (incrementEvents s) (ctrIncrement s) ∧
      (incrementEvents s).length = if s.reg 21#5 = 0#64 then 5 else 7 := by
  let ready := ctrIncrementGate.step s
  have gateData : DataGrants [ctrIncrementGate] s := ⟨rfl, True.intro⟩
  have runGate := fragment_observed counter_stage_fragments_checked.2.1
    (pc.trans (xor_at base _)) loaded entry gateData
  have head : CtrNativeRun base s (observations [ctrIncrementGate] s) ready := runGate
  have chosen := ctr_increment_gate_effect base s pc
  have atSelected : ready.pc = ctrXorPC base (if s.reg 21#5 = 0#64 then 0x148 else 0x152) :=
    congrArg CPU.pc chosen
  by_cases full : s.reg 21#5 = 0#64
  · have atFull := atSelected.trans (congrArg (ctrXorPC base) (if_pos full))
    have next := fragment_observed counter_stage_fragments_checked.2.2.1
      (atFull.trans (xor_at base _)) (head.keeps_code loaded) (head.keeps_exec entry) (advance_data .full ready)
    rw [run_advance] at next
    have front := head.append next
    let advanced := runIncrement .full ready
    have jump : advanced.pc = ctrXorPC base 0x150 := by
      rw [show advanced.pc = _ from (increment_effect ready .full).2.2, if_pos rfl, atFull]
      exact ctr_pc_plus base 0x148 8
    have data : DataGrants [ctrFullJump] advanced := ⟨rfl, True.intro⟩
    have jumped := fragment_observed counter_stage_fragments_checked.2.2.2.1
      (jump.trans (xor_at base _)) (front.keeps_code loaded) (front.keeps_exec entry) data
    have result : ctrIncrement s = ctrFullJump.step advanced := by
      unfold ctrIncrement ctrMode
      rw [if_pos full, if_pos full]
    rw [result, if_pos full, incrementEvents, if_pos full, ← List.append_assoc]
    exact ⟨front.append jumped, by simp only [List.length_append, observations_length]; decide⟩
  · have atLow := atSelected.trans (congrArg (ctrXorPC base) (if_neg full))
    have next := fragment_observed counter_stage_fragments_checked.2.2.2.2.1
      (atLow.trans (xor_at base _)) (head.keeps_code loaded) (head.keeps_exec entry) (advance_data .low32 ready)
    rw [run_advance] at next
    have result : ctrIncrement s = runIncrement .low32 ready := by
      unfold ctrIncrement ctrMode
      rw [if_neg full, if_neg full]
    rw [result, if_neg full, incrementEvents, if_neg full]
    exact ⟨head.append next, by simp only [List.length_append, observations_length]; decide⟩

set_option maxRecDepth 8192 in
theorem ctr_stage_step_observed (base : BitVec 64) (s : CPU) (pc : s.pc = ctrXorPC base 0xc0)
    (permissions : ∀ j < 16, s.mem.canWrite (atByte (stageAddress s) j) 1 = true)
    (loaded : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (stageStepEvents s) (ctrStageStep s) ∧ (stageStepEvents s).length ≤ 43 := by
  let stored := runDecoded storeCounterCode s
  let advanced := ctrIncrement stored
  have writes := fragment_observed counter_stage_fragments_checked.1
    (pc.trans (xor_at base _)) loaded entry (stage_store_data s permissions)
  have atGate : stored.pc = ctrXorPC base 0x144 := by
    rw [show stored.pc = _ from (store_counter_effect s).2.1, pc]
    exact ctr_pc_plus base 0xc0 132
  obtain ⟨next, updatesSize⟩ := ctr_increment_observed base stored atGate (writes.keeps_code loaded) (writes.keeps_exec entry)
  have prefixRun := writes.append next
  have atLatch : advanced.pc = ctrXorPC base 0x166 := (ctr_increment_effect base stored atGate).2.2.2
  have latchData : DataGrants ctrStageLatch advanced := ⟨rfl, rfl, rfl, True.intro⟩
  have repeated := fragment_observed counter_stage_fragments_checked.2.2.2.2.2
    (atLatch.trans (xor_at base _)) (prefixRun.keeps_code loaded) (prefixRun.keeps_exec entry) latchData
  refine ⟨prefixRun.append repeated, ?_⟩
  simp only [stageStepEvents, List.length_append, observations_length,
    show storeCounterCode.length = 33 by decide, show ctrStageLatch.length = 3 by decide]
  change 33 + (incrementEvents stored).length + 3 ≤ _
  rw [updatesSize]
  split <;> decide

set_option maxRecDepth 8192 in
theorem ctr_stage_batch_observed (base : BitVec 64) (s : CPU) (n : Nat) (bound : n ≤ 4)
    (index : s.reg 24#5 = 0#64) (pc : s.pc = ctrXorPC base 0xc0)
    (permissions : ∀ j < 64, s.mem.canWrite (atByte (s.reg 2#5) j) 1 = true)
    (loaded : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (stageBatchEvents s n) (ctrStageBatch s n) ∧ (stageBatchEvents s n).length ≤ 43 * n := by
  induction n with
  | zero => exact ⟨.nil s, Nat.le_refl 0⟩
  | succ n ih =>
    let prior := ctrStageBatch s n
    obtain ⟨earlier, length⟩ := ih (by omega)
    have progressed := ctr_stage_batch_effect base s n (by omega) index pc
    have here : prior.pc = ctrXorPC base 0xc0 := by rw [progressed.pc, if_neg (by omega : n ≠ 4)]
    have rights (j : Nat) (within : j < 16) : prior.mem.canWrite (atByte (stageAddress prior) j) 1 = true := by
      have sp : prior.reg 2#5 = s.reg 2#5 := progressed.registers 2#5 (by unfold ctrStageKeeps; decide)
      have p : atByte (stageAddress prior) j = atByte (s.reg 2#5) (16 * n + j) := by
        rw [stageAddress, sp, progressed.index, atByte, atByte, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [p]
      have allowed : (Access.write (atByte (s.reg 2#5) (16 * n + j)) .byte).permitted s.mem = true := by
        simp only [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one, beq_self_eq_true, Bool.true_and]
        exact permissions _ (by omega)
      have unchanged := earlier.permitted_after _ allowed
      simpa only [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one, beq_self_eq_true, Bool.true_and] using unchanged
    obtain ⟨last, finalLength⟩ :=
      ctr_stage_step_observed base prior here rights (earlier.keeps_code loaded) (earlier.keeps_exec entry)
    refine ⟨earlier.append last, ?_⟩
    rw [stageBatchEvents, List.length_append, Nat.mul_succ]
    change (stageBatchEvents s n).length + (stageStepEvents prior).length ≤ _
    omega

theorem ctr_stage_batch_native (base : BitVec 64) (s : CPU) (n : Nat) (bound : n ≤ 4)
    (index : s.reg 24#5 = 0#64) (pc : s.pc = ctrXorPC base 0xc0)
    (permissions : ∀ j < 64, s.mem.canWrite (atByte (s.reg 2#5) j) 1 = true)
    (loaded : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    ∃ events, CtrNativeRun base s events (ctrStageBatch s n) ∧ events.length ≤ 43 * n :=
  ⟨_, ctr_stage_batch_observed base s n bound index pc permissions loaded entry⟩

def stagePublicRegisters : List Reg := [0#5, 2#5, 9#5, 18#5, 19#5, 20#5, 21#5, 24#5]

set_option maxRecDepth 8192 in
private theorem increment_public {s t : CPU} (same : PublicFlow stagePublicRegisters s t) :
    incrementEvents s = incrementEvents t ∧ PublicFlow stagePublicRegisters (ctrIncrement s) (ctrIncrement t) := by
  have test := public_fragment (ops := [ctrIncrementGate]) (selected := stagePublicRegisters) (by decide +kernel) same
  have args : PublicFlow stagePublicRegisters (ctrIncrementGate.step s) (ctrIncrementGate.step t) := test.2
  have mode := same.regs 21#5 (by simp [stagePublicRegisters])
  by_cases fullS : s.reg 21#5 = 0#64
  · have fullT := mode.symm.trans fullS
    have update := public_fragment (ops := advanceCode .full) (selected := stagePublicRegisters) (by decide +kernel) args
    have args := update.2
    rw [run_advance, run_advance] at args
    have finish := public_fragment (ops := [ctrFullJump]) (selected := stagePublicRegisters) (by decide +kernel) args
    simp only [incrementEvents, ctrIncrement, ctrMode, if_pos fullS, if_pos fullT]
    exact ⟨congrArg₂ List.append test.1 (congrArg₂ List.append update.1 finish.1), finish.2⟩
  · have fullT : t.reg 21#5 ≠ 0#64 := fun z => fullS (mode.trans z)
    have update := public_fragment (ops := advanceCode .low32) (selected := stagePublicRegisters) (by decide +kernel) args
    have args := update.2
    rw [run_advance, run_advance] at args
    simp only [incrementEvents, ctrIncrement, ctrMode, if_neg fullS, if_neg fullT]
    exact ⟨congrArg₂ List.append test.1 update.1, args⟩

theorem ctr_stage_public_trace {s t : CPU} (n : Nat) (same : PublicFlow stagePublicRegisters s t) :
    stageBatchEvents s n = stageBatchEvents t n ∧ PublicFlow stagePublicRegisters (ctrStageBatch s n) (ctrStageBatch t n) := by
  induction n with
  | zero => exact ⟨rfl, same⟩
  | succ n ih =>
    have stores := public_fragment (ops := storeCounterCode) (selected := stagePublicRegisters) (by decide +kernel) ih.2
    have next := increment_public stores.2
    have tail := public_fragment (ops := ctrStageLatch) (selected := stagePublicRegisters) (by decide +kernel) next.2
    exact ⟨congrArg₂ List.append ih.1 (congrArg₂ List.append (congrArg₂ List.append stores.1 next.1) tail.1), tail.2⟩

end Crypto.AES128CTR.RISCV64
