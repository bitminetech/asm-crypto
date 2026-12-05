import Proofs.BlsFp12Frobenius.RISCVBasicStages
import Proofs.AES128CTR.RISCV64RegisterFrame

namespace Crypto.BlsFp12Frobenius.RISCV64

open Crypto.RISCV64 (CPU Reg reg_advance reg_put)

def Op.keeps (op : Op) (r : Reg) : Bool :=
  match op with
  | .ordinary a => a.registerTarget != some r
  | .unsignedHalfword dst _ _ => dst != r

theorem Op.keeps_reg (op : Op) (s : CPU) (r : Reg) (h : op.keeps r = true) :
    (op.step s).reg r = s.reg r := by
  cases op with
  | ordinary op => exact op.keeps_register s r (bne_iff_ne.mp h)
  | unsignedHalfword dst base off =>
    have away : dst ≠ r := by
      have ne : (dst != r) = true := h
      exact bne_iff_ne.mp ne
    by_cases zero : r = 0
    · subst r; rfl
    · simp only [Op.step, reg_put, reg_advance, if_neg zero, if_neg (Ne.symm away)]

theorem run_keeps_register (ops : List Op) (s : CPU) (r : Reg) (h : ops.all (·.keeps r) = true) :
    (run ops s).reg r = s.reg r := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    obtain ⟨first, later⟩ := Bool.and_eq_true_iff.mp h
    exact (ih _ later).trans (i.keeps_reg s r first)

theorem fragments_keep (s : CPU) (r : Reg) (publicReg : r = 3#5 ∨ r = 4#5) :
    (run capture s).reg r = s.reg r ∧ (run addresses s).reg r = s.reg r ∧
    (run copySetup s).reg r = s.reg r ∧ (run readyNegate s).reg r = s.reg r ∧
    (run [callNegate] s).reg r = s.reg r ∧ (run readyMultiply s).reg r = s.reg r ∧
    (run [callMultiply] s).reg r = s.reg r ∧ (run count s).reg r = s.reg r ∧
    (run leave s).reg r = s.reg r := by
  rcases publicReg with rfl | rfl <;>
    exact ⟨run_keeps_register _ _ _ (by decide +kernel), run_keeps_register _ _ _ (by decide +kernel),
      run_keeps_register _ _ _ (by decide +kernel), run_keeps_register _ _ _ (by decide +kernel),
      run_keeps_register _ _ _ (by decide +kernel), run_keeps_register _ _ _ (by decide +kernel),
      run_keeps_register _ _ _ (by decide +kernel), run_keeps_register _ _ _ (by decide +kernel),
      run_keeps_register _ _ _ (by decide +kernel)⟩

end Crypto.BlsFp12Frobenius.RISCV64
