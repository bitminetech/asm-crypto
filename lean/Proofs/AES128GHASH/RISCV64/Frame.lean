import Proofs.AES128GHASH.RISCV64.Multiply
import Proofs.AES128CTR.RISCV64RegisterFrame

namespace AES128GHASH.RV64

open Crypto.RISCV64 (CPU Reg)

def loopSaved : List Reg := [1, 2, 3, 4, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31]

private theorem body_saved (r : Reg) (saved : r ∈ loopSaved) :
    tail.all (fun op => decide (op.registerTarget ≠ some r)) = true := by
  have frame : loopSaved.all (fun r => tail.all (fun op => decide (op.registerTarget ≠ some r))) = true :=
    by decide +kernel
  exact List.all_eq_true.mp frame r saved

private theorem latch_saved (r : Reg) (saved : r ∈ loopSaved) :
    latch.all (fun op => decide (op.registerTarget ≠ some r)) = true := by
  have frame : loopSaved.all (fun r => latch.all (fun op => decide (op.registerTarget ≠ some r))) = true :=
    by decide +kernel
  exact List.all_eq_true.mp frame r saved

private theorem mask_saved (s : CPU) (r : Reg) (saved : r ∈ loopSaved) :
    (execMask s).reg r = s.reg r := by
  have different : r ≠ 30#5 := by
    intro equality
    subst r
    exact (show ¬ (30#5 : Reg) ∈ loopSaved by decide) saved
  by_cases zero : r = 0#5
  · subst r
    exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · have nonzero : r ≠ (0 : Reg) := zero
    rw [execMask, Crypto.RISCV64.reg_put, if_neg nonzero, if_neg different, Crypto.RISCV64.reg_advance]

theorem cycle_keeps (s : CPU) (r : Reg) (saved : r ∈ loopSaved) :
    (cycle s).reg r = s.reg r := by
  have bodyKeep : (body s).reg r = s.reg r := by
    change (Crypto.AES128CTR.RISCV64.runDecoded tail (execMask s)).reg r = s.reg r
    refine (Crypto.AES128CTR.RISCV64.run_keeps_register tail (execMask s) r ?_).trans (mask_saved s r saved)
    intro op inside
    exact of_decide_eq_true (List.all_eq_true.mp (body_saved r saved) op inside)
  change (Crypto.AES128CTR.RISCV64.runDecoded latch (body s)).reg r = s.reg r
  refine (Crypto.AES128CTR.RISCV64.run_keeps_register latch (body s) r ?_).trans bodyKeep
  intro op inside
  exact of_decide_eq_true (List.all_eq_true.mp (latch_saved r saved) op inside)

theorem multiply_keeps (s : CPU) (r : Reg) (saved : r ∈ loopSaved) (n : Nat) :
    (runMultiply s n).reg r = s.reg r := by
  induction n with
  | zero => rfl
  | succ n ih => exact (cycle_keeps (runMultiply s n) r saved).trans ih

#print axioms multiply_keeps
end AES128GHASH.RV64
