import Proofs.BlsFpPow.RISCVStandardTablePath

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute copyLoop runCopy Copied)

open Crypto.RISCV64 (CPU Addr Reg)

private theorem compare_limit : ∀ i : Fin 16,
    (BitVec.ofNat 64 i.val + 1#64).ult 16#64 = decide (i.val + 1 < 16) := by decide +kernel

private theorem table_latch_exec (s : CPU) :
    execute tableLatch s = tableJump.step (execute tableAdvance s) := rfl

set_option maxRecDepth 16000 in
private theorem table_latch_fields (s ready : CPU) (n : Nat) (advance : Advance s ready)
    (take : (ready.reg 19#5).ult (ready.reg 5#5) = decide (n + 1 < 16)) :
    let out := tableJump.step ready
    out.pc = (if n + 1 < 16 then s.pc - 12#64 else s.pc + 12#64) ∧
      out.reg 19#5 = s.reg 19#5 + 1#64 ∧ out.reg 20#5 = s.reg 20#5 + 48#64 ∧
      out.mem = s.mem ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 9#5 = s.reg 9#5 ∧ out.reg 18#5 = s.reg 18#5 := by
  dsimp only
  have branch : tableJump.step ready =
    (if (ready.reg 19#5).ult (ready.reg 5#5) then {ready with pc := ready.pc + (-20#64)} else ready.advance 4) := rfl
  have preserve : (tableJump.step ready).regs = ready.regs ∧ (tableJump.step ready).mem = ready.mem := by
    rw [branch]
    split <;> exact ⟨rfl, rfl⟩
  have keep (r : Reg) : (tableJump.step ready).reg r = ready.reg r := by
    simp only [CPU.reg, preserve.1]
  refine ⟨?_, (keep _).trans advance.counter, (keep _).trans advance.cursor, preserve.2.trans advance.memory,
    (keep _).trans advance.stack, (keep _).trans advance.output, (keep _).trans advance.exponent⟩
  by_cases more : n + 1 < 16
  · have applied : (ready.reg 19#5).ult (ready.reg 5#5) = true := take.trans (decide_eq_true more)
    have state : tableJump.step ready = {ready with pc := ready.pc + (-20#64)} := branch.trans (if_pos applied)
    rw [state]
    change ready.pc + (-20#64) = _
    rw [if_pos more, advance.pc, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  · have applied : ¬((ready.reg 19#5).ult (ready.reg 5#5) = true) := by
      rw [take, decide_eq_false more]
      decide
    have state : tableJump.step ready = ready.advance 4 := branch.trans (if_neg applied)
    rw [state]
    change ready.pc + 4#64 = _
    rw [if_neg more, advance.pc, BitVec.add_assoc]
    rfl

set_option maxRecDepth 16000 in
theorem table_latch_effect (s : CPU) (i : Fin 16) (index : s.reg 19#5 = BitVec.ofNat 64 i.val) :
    let out := execute tableLatch s
    out.pc = (if i.val + 1 < 16 then s.pc - 12#64 else s.pc + 12#64) ∧
      out.reg 19#5 = s.reg 19#5 + 1#64 ∧ out.reg 20#5 = s.reg 20#5 + 48#64 ∧
      out.mem = s.mem ∧ out.reg 2#5 = s.reg 2#5 ∧
      out.reg 9#5 = s.reg 9#5 ∧ out.reg 18#5 = s.reg 18#5 := by
  let ready := execute tableAdvance s
  have advance := table_advance_effect s
  have take : (ready.reg 19#5).ult (ready.reg 5#5) = decide (i.val + 1 < 16) := by
    rw [advance.counter, advance.compare, index, compare_limit]
  dsimp only
  rw [table_latch_exec]
  exact table_latch_fields s ready i.val advance take

end Crypto.BlsFpPow.RISCV64.Standard
