import Proofs.BlsFpPow.RISCVStandardLinked
import Proofs.BlsFpMul.RISCVStandardFrame

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op)

open Crypto.RISCV64 (Addr CPU Access Reg)

private def target : Op → Option Reg
  | .core i => i.target
  | .shiftNibble => some 5#5
  | .branchSigned .. => none

private theorem untouched (op : Op) (s : CPU) (r : Reg) (safe : target op ≠ some r) :
    (op.step s).reg r = s.reg r := by
  cases op with
  | core i => exact i.keeps_register s r safe
  | shiftNibble =>
    have notDst : r ≠ 5#5 := fun h => safe (congrArg some h.symm)
    change ((s.advance 4).put 5#5 (s.reg 5 >>> ((s.reg 6).setWidth 6).toNat)).reg r = _
    rw [Crypto.RISCV64.reg_put, if_neg notDst, Crypto.RISCV64.reg_advance]
    split
    · rename_i zero
      rw [zero, Crypto.RISCV64.reg_zero]
    · rfl
  | branchSigned sign off => simp only [Op.step]; split <;> rfl

private theorem wrapper_checked (r : Reg) (keep : r = 3#5 ∨ r = 4#5) :
    (Crypto.BlsFpPow.Standard.riscvInstructions.all fun bytes => (decodeChunk bytes).any (fun op => !(target op == some r))) = true := by
  rcases keep with rfl | rfl <;> decide +kernel

private theorem child_checked (r : Reg) (keep : r = 3#5 ∨ r = 4#5) :
    (Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.all fun op => !(op.target == some r)) = true := by
  rcases keep with rfl | rfl <;> decide +kernel

private theorem Serial.platform {base : Addr} {s t : CPU} {events : List (List Access)}
    (path : Serial base s events t) (r : Reg) (keep : r = 3#5 ∨ r = 4#5) : t.reg r = s.reg r := by
  induction path with
  | nil => rfl
  | @step s t op off tail site _ _ _ _ _ ih =>
    have listed : site.bytes ∈ Crypto.BlsFpPow.Standard.riscvInstructions :=
      (congrArg (fun xs => site.bytes ∈ xs) site.partition).mpr (by simp)
    have safe : target op ≠ some r := by
      simpa only [site.decoded, Option.any_some, Bool.not_eq_true', beq_eq_false_iff_ne] using
        List.all_eq_true.mp (wrapper_checked r keep) site.bytes listed
    exact ih.trans (untouched op s r safe)

theorem Native.platform {base : Addr} {s t : CPU} {events : List (List Access)}
    (path : Native base s events t) (r : Reg) (keep : r = 3#5 ∨ r = 4#5) : t.reg r = s.reg r := by
  induction path with
  | done => rfl
  | wrapper current _ ih => exact ih.trans (current.platform r keep)
  | product _ _ current _ ih =>
    apply ih.trans (current.keeps_register r ?_)
    intro op listed
    simpa only [Bool.not_eq_true', beq_eq_false_iff_ne] using
      List.all_eq_true.mp (child_checked r keep) op listed

end Crypto.BlsFpPow.RISCV64.Standard
