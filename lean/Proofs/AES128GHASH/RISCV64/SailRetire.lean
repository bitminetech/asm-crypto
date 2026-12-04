import Proofs.AES128GHASH.RISCV64.ISA
import Proofs.AES128GHASH.RISCV64.SailLiveMask
import Proofs.RISCV64.SailOperandProof

namespace AES128GHASH.RV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open LeanRV64D

def GhashOp.ordinary : GhashOp → Bool
  | .mask => true
  | .aes (.core op) => validPoly op
  | .aes _ => false

theorem cycle_ordinary : cycleCode.all GhashOp.ordinary = true := by decide +kernel

theorem GhashOp.retires {m : Machine} {s : CPU} {ast : instruction} {op : GhashOp}
    (board : ScalarBoard m) (view : StateAgrees m s) (even : s.pc.toNat % 2 = 0)
    (valid : op.ordinary = true) (memory : OperandMemory s (op.accesses s))
    (projected : projectGhash (op.width, ast) = some op) :
    RetiresTo m op.width ast (op.step s) := by
  cases op with
  | mask =>
    unfold projectGhash at projected
    split at projected
    next =>
      split at projected
      · have same : ast = maskAST := by
          simp_all only [GhashOp.width, Prod.mk.injEq, true_and, maskAST]
        rw [same]
        exact mask_retires m s view
      · contradiction
    next => simp at projected
  | aes op =>
    cases op with
    | core legacy =>
      have projection : polyInstruction (legacy.width, ast) = some legacy := by
        unfold projectGhash at projected
        split at projected
        · split at projected <;> simp at projected
        · simpa [GhashOp.width, Crypto.AES128CTR.RISCV64.Op.width] using projected
      exact polyOperand_retire board view even valid memory projection
    | loadUnsignedWord | setIfZero | xorImmediate | branchNonnegative =>
      simp [GhashOp.ordinary] at valid

#print axioms GhashOp.retires
end AES128GHASH.RV64
