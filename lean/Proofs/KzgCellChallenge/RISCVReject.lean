import Proofs.KzgCellChallenge.RISCVCapacity

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Crypto.Kzg.CellChallenge.RISCV64.Qualified
open Crypto.RISCV64 (CPU Instruction)
open Crypto.Poly1305.RISCV64 (execute Op)

theorem guard_link (s : CPU) : (execute checkOps s).reg 1#5 = s.reg 1#5 := by
  rw [← List.take_append_drop 10 checkOps, Crypto.Poly1305.RISCV64.execute_append, count_effect]
  simp (config := {decide := true}) [checkOps, execute, counted, scalar, liftInstruction,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, CPU.advance, CPU.put, CPU.reg, Vector.getElem_set]
  split <;> simp (config := {decide := true}) [Vector.getElem_set]

theorem short_result (s : CPU) :
    execute shortOps s = {s.put 10#5 1#64 with pc := s.reg 1#5 &&& ~~~(1#64)} := by
  simp (config := {decide := true}) [shortOps, execute, scalar, liftInstruction, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Crypto.RISCV64.reg_zero, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
  rfl

theorem short_execution (s : CPU)
    (small : (s.mem.read64 (s.reg 11#5)).toNat < (required s).toNat) :
    let checked := execute checkOps s
    let out := execute shortOps checked
    checked.pc = s.pc + 50#64 ∧ out.reg 10#5 = 1#64 ∧ out.mem = s.mem ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.pc = s.reg 1#5 &&& ~~~(1#64) := by
  have h := guard_effect s
  dsimp only
  rw [short_result, guard_link, h.pc, if_neg (Nat.not_le.mpr small)]
  generalize execute checkOps s = t at h ⊢
  simp (config := {decide := true}) [CPU.put, CPU.reg, Vector.getElem_set, h.memory]
  exact h.stack

#print axioms short_execution
end Crypto.Kzg.CellChallenge.RISCV64.Qualified
