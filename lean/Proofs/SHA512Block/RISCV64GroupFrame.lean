import Proofs.SHA512Block.RISCV64GroupEffect
import Proofs.Poly1305.RISCV64Replay

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU Reg Instruction Addr)
open Crypto.Poly1305.RISCV64 (Op execute)

def preservesReg (r : Reg) : Op → Bool
  | .core (.core (.scalar ⟨.add d .., _⟩))
  | .core (.core (.scalar ⟨.xor d .., _⟩))
  | .core (.core (.scalar ⟨.or d .., _⟩))
  | .core (.core (.scalar ⟨.and d .., _⟩))
  | .core (.core (.scalar ⟨.addi d .., _⟩))
  | .core (.core (.scalar ⟨.andi d .., _⟩))
  | .core (.core (.scalar ⟨.auipc d .., _⟩))
  | .core (.core (.scalar ⟨.slli d .., _⟩))
  | .core (.core (.scalar ⟨.srli d .., _⟩))
  | .core (.core (.scalar ⟨.load _ d .., _⟩)) => decide (r ≠ d)
  | .core (.core (.scalar ⟨.store .., _⟩))
  | .core (.core (.scalar ⟨.branch .., _⟩))
  | .core (.core (.scalar ⟨.jump .., _⟩))
  | .core (.core (.scalar ⟨.ret, _⟩)) => true
  | _ => false

private theorem step_reg_kept (r : Reg) (i : Op) (s : CPU)
    (kept : preservesReg r i = true) : (i.step s).reg r = s.reg r := by
  by_cases z : r = 0
  · subst r
    simp only [Crypto.RISCV64.reg_zero]
  cases i with
  | core first =>
    cases first with
    | core hmac =>
      cases hmac with
      | scalar inst =>
        obtain ⟨op, width⟩ := inst
        cases op <;>
          simp only [preservesReg, Bool.false_eq_true, decide_eq_true_eq] at kept
        all_goals
          simp only [Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
            Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
            Crypto.RISCV64.reg_write, if_neg z]
        all_goals first | rfl | (simp only [if_neg kept]) | (split <;> rfl)
      | sub | lui | jal => cases kept
    | addImmediateWord => cases kept
  | mul | sltu => cases kept

theorem run_reg_kept (r : Reg) (ops : List Op) (s : CPU)
    (kept : ops.all (preservesReg r) = true) : (execute ops s).reg r = s.reg r := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at kept
    exact (ih (op.step s) kept.2).trans (step_reg_kept r op s kept.1)

theorem run_linear_pc (ops : List Op) (s : CPU) (linear : ops.all Op.linear = true) :
    (execute ops s).pc = s.pc + BitVec.ofNat 64 (ops.map Op.width).sum := by
  induction ops generalizing s with
  | nil => simp [execute]
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at linear
    change (execute rest (op.step s)).pc = _
    rw [ih (op.step s) linear.2, op.linear_pc linear.1]
    simp only [List.map_cons, List.sum_cons, BitVec.ofNat_add, BitVec.add_assoc]

set_option maxRecDepth 16384 in
theorem group_control (s : CPU) :
    let out := execute (groupPrefix 8) s
    out.pc = s.pc + 0x470#64 ∧ out.reg 26#5 = s.reg 26#5 ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.reg 10#5 = s.reg 10#5 ∧
      out.reg 11#5 = s.reg 11#5 ∧ out.reg 12#5 = s.reg 12#5 := by
  refine ⟨?_, run_reg_kept _ _ _ (by decide +kernel), run_reg_kept _ _ _ (by decide +kernel),
    run_reg_kept _ _ _ (by decide +kernel), run_reg_kept _ _ _ (by decide +kernel),
    run_reg_kept _ _ _ (by decide +kernel)⟩
  have width : ((groupPrefix 8).map Op.width).sum = 0x470 := by decide +kernel
  rw [run_linear_pc _ _ (by decide +kernel), width]

end Crypto.SHA512Block.RISCV64
