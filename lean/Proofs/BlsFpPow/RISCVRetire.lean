import Proofs.BlsFpPow.RISCVCode
import Proofs.RISCV64.SailControlFlow

namespace Crypto.BlsFpPow.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions

private theorem project_core {bytes : Nat} {ast : instruction} {op : Crypto.Poly1305.RISCV64.Op}
    (matched : project (bytes, ast) = some (.core op)) : polyInstruction (bytes, ast) = some op := by
  unfold project at matched
  split at matched <;> simp_all

private theorem project_shift {bytes : Nat} {ast : instruction}
    (matched : project (bytes, ast) = some .shiftNibble) :
    ast = .RTYPE (.Regidx 6#5, .Regidx 5#5, .Regidx 5#5, .SRL) := by
  unfold project at matched
  split at matched <;> simp_all

private theorem project_branch {bytes : Nat} {ast : instruction} {nonnegative : Bool} {off : BitVec 13}
    (matched : project (bytes, ast) = some (.branchSigned nonnegative off)) :
    ast = .BTYPE (off, .Regidx 0#5, .Regidx 19#5, Op.branchCode nonnegative) := by
  unfold project at matched
  split at matched <;> simp_all [Op.branchCode]

private theorem even_extension (off : BitVec 13) (even : off.toNat % 2 = 0) :
    (off.signExtend 64).toNat % 2 = 0 := by
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth]
  have fits : off.toNat < 2 ^ 64 := (off.isLt).trans (by decide)
  rw [Nat.mod_eq_of_lt fits, Nat.add_mod, even]
  cases off.msb <;> decide

set_option maxRecDepth 12000 in
theorem retire {m : Machine} {s : CPU} {ast : instruction} {op : Op}
    (board : ScalarBoard m) (view : StateAgrees m s) (even : s.pc.toNat % 2 = 0)
    (valid : op.valid = true) (memory : OperandMemory s (op.accesses s))
    (matched : project (op.width, ast) = some op) :
    RetiresTo m op.width ast (op.step s) := by
  cases op with
  | core instruction => exact polyOperand_retire board view even valid memory (project_core matched)
  | shiftNibble =>
    rw [project_shift matched]
    exact shift_nibble_retires m s view
  | branchSigned nonnegative off =>
    rw [project_branch matched]
    have offsetEven : off.toNat % 2 = 0 := beq_iff_eq.mp valid
    exact signed_branch_retires m s view nonnegative off _ board.misa (by decide +kernel)
      (evenAddress_add even (even_extension off offsetEven))

end Crypto.BlsFpPow.RISCV64
