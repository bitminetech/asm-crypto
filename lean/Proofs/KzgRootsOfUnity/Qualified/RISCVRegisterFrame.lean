import Proofs.KzgRootsOfUnity.Qualified.RISCVPrelude
import Proofs.X25519Invert.RISCV64Platform

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64

def Op.registerTarget : Op → Option Reg
  | .core op => op.registerTarget
  | .shiftLeft dst .. => some dst

theorem Op.keeps_register (op : Op) (s : CPU) (r : Reg) (outside : op.registerTarget ≠ some r) :
    (op.step s).reg r = s.reg r := by
  cases op with
  | core op => exact op.keeps_register s r outside
  | shiftLeft dst src count =>
    have distinct : r ≠ dst := fun h => outside (by rw [h]; rfl)
    by_cases zero : r = 0#5
    · subst r
      change ((s.advance 4).put dst _).reg 0#5 = s.reg 0#5
      simp
      exact (reg_zero s).symm
    · simp [Op.step, reg_put, distinct, zero]

theorem kept_register (code : List Op) (s : CPU) (r : Reg)
    (kept : code.all (fun op => !(op.registerTarget == some r)) = true) :
    (runCode code s).reg r = s.reg r := by
  induction code generalizing s with
  | nil => rfl
  | cons op rest ih =>
    rw [List.all_cons, Bool.and_eq_true] at kept
    exact (ih _ kept.2).trans (op.keeps_register s r (by simpa using kept.1))

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
