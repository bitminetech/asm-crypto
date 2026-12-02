import Proofs.AES128CTR.RISCV64CounterStore

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Reference (CTRIncrement)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op width)

def ctrEmptyCheck : Op := scalar (.branch .eq 20 0 0x10e#64) 4
def ctrIndexReset : Op := scalar (.addi 24 0 0) 2
def ctrIncrementGate : Op := scalar (.branch .ne 21 0 14#64) 4
def ctrFullJump : Op := scalar (.jump 22#64) 2
def ctrStageLatch : List Op :=
  [scalar (.addi 24 24 16) 2, scalar (.addi 5 0 64) 4, scalar (.branch .ltu 24 5 (-172#64)) 4]

set_option maxRecDepth 8192 in
theorem ctr_control_code_bound :
    ((ctrXorInstructions.drop 63).take 2).mapM decodeChunk = some [ctrEmptyCheck, ctrIndexReset] ∧
    ctrXorInstructions[98]?.bind decodeChunk = some ctrIncrementGate ∧
    ctrXorInstructions[102]?.bind decodeChunk = some ctrFullJump ∧
    ((ctrXorInstructions.drop 109).take 3).mapM decodeChunk = some ctrStageLatch := by
  decide +kernel

def ctrMode (s : CPU) : CTRIncrement := if s.reg 21#5 = 0#64 then .full else .low32

theorem ctr_empty_check_effect (base : BitVec 64) (s : CPU) (pc : s.pc = ctrXorPC base 0xba) :
    ctrEmptyCheck.step s = {s with pc := ctrXorPC base (if s.reg 20#5 = 0#64 then 0x1c8 else 0xbe)} := by
  change (if s.reg 20#5 == s.reg 0#5 then {s with pc := s.pc + 0x10e#64} else s.advance 4) = _
  rw [show s.reg 0#5 = 0#64 from rfl]
  by_cases empty : s.reg 20#5 = 0#64
  · simp only [empty, beq_self_eq_true, if_true]
    rw [pc, ctr_pc_plus]
  · simp only [beq_iff_eq, if_neg empty]
    change {s with pc := s.pc + 4#64} = _
    rw [pc, ctr_pc_plus]

theorem ctr_index_reset_effect (s : CPU) : ctrIndexReset.step s = (s.advance 2).put 24#5 0#64 := by
  change (s.advance 2).put 24#5 (s.reg 0#5 + 0#64) = _
  rw [show s.reg 0#5 = 0#64 from rfl]
  rfl

theorem ctr_increment_gate_effect (base : BitVec 64) (s : CPU) (pc : s.pc = ctrXorPC base 0x144) :
    ctrIncrementGate.step s = {s with pc := ctrXorPC base (if s.reg 21#5 = 0#64 then 0x148 else 0x152)} := by
  change (if !(s.reg 21#5 == s.reg 0#5) then {s with pc := s.pc + 14#64} else s.advance 4) = _
  rw [show s.reg 0#5 = 0#64 from rfl]
  by_cases full : s.reg 21#5 = 0#64
  · simp only [full, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, if_false, if_true]
    change {s with pc := s.pc + 4#64} = _
    rw [pc, ctr_pc_plus]
  · have nonzero : (s.reg 21#5 == 0#64) = false := Bool.eq_false_iff.mpr (fun h => full (beq_iff_eq.mp h))
    simp only [nonzero, Bool.not_false, if_true, if_neg full]
    rw [pc, ctr_pc_plus]

private theorem run_increment_keeps (mode : CTRIncrement) (s : CPU) (r : Reg)
    (hi : r ≠ 22#5) (lo : r ≠ 23#5) (a : r ≠ 6#5) (b : r ≠ 7#5) : (runIncrement mode s).reg r = s.reg r := by
  have shape : runIncrement mode s = runDecoded ((incrementCode mode).map Prod.snd) s := by
    simp only [runIncrement, runDecoded, List.foldl_map]
  rw [shape]
  apply run_keeps_register
  cases mode <;> simp only [incrementCode, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
  · intro op present
    rcases present with h | h | h <;> subst op
    · exact fun h => lo (Option.some.inj h).symm
    · exact fun h => a (Option.some.inj h).symm
    · exact fun h => hi (Option.some.inj h).symm
  · intro op present
    rcases present with h | h | h | h | h | h <;> subst op
    · exact fun h => a (Option.some.inj h).symm
    · exact fun h => a (Option.some.inj h).symm
    · exact fun h => a (Option.some.inj h).symm
    · exact fun h => b (Option.some.inj h).symm
    · exact fun h => b (Option.some.inj h).symm
    · exact fun h => lo (Option.some.inj h).symm

def ctrIncrement (s : CPU) : CPU :=
  let selected := ctrIncrementGate.step s
  let next := runIncrement (ctrMode s) selected
  if s.reg 21#5 = 0#64 then ctrFullJump.step next else next

private theorem full_jump_effect (s : CPU) : ctrFullJump.step s = {s with pc := s.pc + 22#64} := rfl

attribute [local irreducible] runIncrement

set_option maxRecDepth 8192 in
theorem ctr_increment_effect (base : BitVec 64) (s : CPU) (pc : s.pc = ctrXorPC base 0x144) :
    let out := ctrIncrement s
    counterRegisters out = (counterRegisters s).advance (ctrMode s) ∧ out.mem = s.mem ∧
    (∀ r : Reg, r ≠ 22#5 → r ≠ 23#5 → r ≠ 6#5 → r ≠ 7#5 → out.reg r = s.reg r) ∧
    out.pc = ctrXorPC base 0x166 := by
  let selected := ctrIncrementGate.step s
  let mode := ctrMode s
  let next := runIncrement mode selected
  have selectedShape := ctr_increment_gate_effect base s pc
  obtain ⟨counter, mem, cursor⟩ := increment_effect selected mode
  have values : counterRegisters selected = counterRegisters s := by rw [show selected = _ from selectedShape]; rfl
  have oldMem : selected.mem = s.mem := by rw [show selected = _ from selectedShape]
  have oldRegs (r : Reg) : selected.reg r = s.reg r := by
    unfold Crypto.RISCV64.CPU.reg
    rw [show selected = _ from selectedShape]
  have kept (r : Reg) (a : r ≠ 22#5) (b : r ≠ 23#5) (c : r ≠ 6#5) (d : r ≠ 7#5) : next.reg r = s.reg r :=
    (run_increment_keeps mode selected r a b c d).trans (oldRegs r)
  have advanced : counterRegisters next = (counterRegisters s).advance mode :=
    counter.trans (congrArg (·.advance mode) values)
  have out : ctrIncrement s = if s.reg 21#5 = 0#64 then ctrFullJump.step next else next := rfl
  dsimp only
  rw [out]
  by_cases full : s.reg 21#5 = 0#64
  · rw [if_pos full, full_jump_effect]
    refine ⟨advanced, mem.trans oldMem, kept, ?_⟩
    have fullMode : mode = .full := if_pos full
    change next.pc + 22#64 = _
    rw [show next.pc = _ from cursor, fullMode, if_pos rfl, show selected = _ from selectedShape]
    simp only [if_pos full]
    rw [ctr_pc_plus, ctr_pc_plus]
  · rw [if_neg full]
    refine ⟨advanced, mem.trans oldMem, kept, ?_⟩
    have lowMode : mode = .low32 := if_neg full
    change next.pc = _
    rw [show next.pc = _ from cursor, lowMode, if_neg (by decide : CTRIncrement.low32 ≠ .full), show selected = _ from selectedShape]
    simp only [if_neg full]
    exact ctr_pc_plus base 0x152 20

private theorem stage_latch_branch (s : CPU) :
    (scalar (.branch .ltu 24 5 (-172#64)) 4).step s =
      if BitVec.ult (s.reg 24#5) (s.reg 5#5) then {s with pc := s.pc + (-172#64)} else s.advance 4 := rfl

private theorem stage_branch_reg (s : CPU) (r : Reg) : ((scalar (.branch .ltu 24 5 (-172#64)) 4).step s).reg r = s.reg r := by
  rw [stage_latch_branch]
  split
  · unfold Crypto.RISCV64.CPU.reg
    rfl
  · exact Crypto.RISCV64.reg_advance s 4 r

set_option maxRecDepth 8192 in
theorem ctr_stage_latch_effect (base : BitVec 64) (s : CPU) (i : Fin 4) (pc : s.pc = ctrXorPC base 0x166)
    (index : s.reg 24#5 = BitVec.ofNat 64 (16 * i.val)) :
    let out := runDecoded ctrStageLatch s
    out.reg 24#5 = BitVec.ofNat 64 (16 * (i.val + 1)) ∧ out.mem = s.mem ∧
    (∀ r : Reg, r ≠ 24#5 → r ≠ 5#5 → out.reg r = s.reg r) ∧
    out.pc = ctrXorPC base (if i.val + 1 < 4 then 0xc0 else 0x170) := by
  let value := BitVec.ofNat 64 (16 * (i.val + 1))
  let ready := (((s.advance 2).put 24#5 value).advance 4).put 5#5 64#64
  have stepIndex : s.reg 24#5 + 16#64 = value := by
    rw [index]
    change BitVec.ofNat 64 (16 * i.val) + 16#64 = BitVec.ofNat 64 (16 * (i.val + 1))
    rw [Nat.mul_succ, BitVec.ofNat_add]
  have setup : runDecoded (ctrStageLatch.take 2) s = ready := by
    change (((s.advance 2).put 24#5 (s.reg 24#5 + 16#64)).advance 4).put 5#5 64#64 = _
    rw [stepIndex]
  have code : runDecoded ctrStageLatch s = (scalar (.branch .ltu 24 5 (-172#64)) 4).step ready := by
    change (scalar (.branch .ltu 24 5 (-172#64)) 4).step (runDecoded (ctrStageLatch.take 2) s) = _
    rw [setup]
  have next : ready.reg 24#5 = value := by simp (config := {decide := true}) [ready, Crypto.RISCV64.reg_put]
  have limit : ready.reg 5#5 = 64#64 := by simp (config := {decide := true}) [ready, Crypto.RISCV64.reg_put]
  have compare : BitVec.ult value 64#64 = decide (i.val + 1 < 4) := by fin_cases i <;> decide +kernel
  have atBranch : ready.pc = ctrXorPC base 0x16c := by
    simp only [ready, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, pc, ctr_pc_plus]
  have back : ready.pc + (-172#64) = ctrXorPC base 0xc0 := by
    rw [atBranch, ctrXorPC, ctrXorPC, BitVec.add_assoc]
    rfl
  rw [code]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [stage_branch_reg]
    exact next
  · rw [stage_latch_branch]
    split <;> rfl
  · intro r a b
    rw [stage_branch_reg]
    by_cases z : r = 0#5
    · subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero s).symm
    · simp [ready, Crypto.RISCV64.reg_put, z, a, b]
  · rw [stage_latch_branch, next, limit, compare]
    by_cases more : i.val + 1 < 4
    · simp only [more, decide_true, if_true]
      exact back
    · simp only [more, decide_false, Bool.false_eq_true, if_false, Crypto.RISCV64.pc_advance, atBranch, ctr_pc_plus]

end Crypto.AES128CTR.RISCV64
