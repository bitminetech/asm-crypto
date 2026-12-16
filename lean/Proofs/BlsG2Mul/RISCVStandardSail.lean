import Proofs.RISCV64.Generated.SailBlsG2MulProfileDecode
import Proofs.X25519Invert.RISCV64SailRetire

namespace Crypto.BlsG2Mul.Standard.RISCV64

open Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op valid callerInstruction shift_retires)

set_option maxRecDepth 16000

theorem wrapper_valid :
    (Crypto.BlsG2MulProfileImage.riscvInstructions.all
      fun c => (Crypto.P256.PointMul.RISCV64.decodeChunk c).any valid) = true := by decide +kernel

private theorem core_retires {m : Machine} {s : CPU} {ast : LeanRV64D.instruction} {op : Crypto.AES128CTR.RISCV64.Op}
    (board : ScalarBoard m) (view : StateAgrees m s) (even : s.pc.toNat % 2 = 0)
    (legal : valid (.core op) = true) (mem : OperandMemory s (op.accesses s))
    (projected : aesInstruction (op.width, ast) = some op) : RetiresTo m op.width ast (op.step s) := by
  generalize w : op.width = bytes at projected ⊢
  unfold aesInstruction at projected
  simp only at projected
  split at projected
  next => obtain rfl := Option.some.inj projected; contradiction
  next => obtain rfl := Option.some.inj projected; contradiction
  next => obtain rfl := Option.some.inj projected; contradiction
  next imm r =>
    obtain rfl := Option.some.inj projected
    cases r
    subst bytes
    exact aes_bgez_retires m s view _ _ _ board.misa (by decide)
      (evenAddress_add even (beq_iff_eq.mp legal))
  next =>
    cases eq : polyInstruction (bytes, ast) with
    | none => simp [eq] at projected
    | some byOperand =>
      have same : Crypto.AES128CTR.RISCV64.Op.core byOperand = op := by simpa [eq] using projected
      subst op
      subst bytes
      exact polyOperand_retire board view even legal mem eq

theorem caller_operands_retire {m : Machine} {s : CPU} {ast : LeanRV64D.instruction} {op : Op}
    (board : ScalarBoard m) (view : StateAgrees m s) (even : s.pc.toNat % 2 = 0)
    (legal : valid op = true) (mem : OperandMemory s (op.accesses s))
    (projected : callerInstruction (op.width, ast) = some op) : RetiresTo m op.width ast (op.step s) := by
  generalize w : op.width = bytes at projected ⊢
  unfold callerInstruction at projected
  simp only at projected
  split at projected
  next count src dst =>
    obtain rfl := Option.some.inj projected
    cases count; cases src; cases dst
    subst bytes
    exact shift_retires m s view _ _ _
  next =>
    cases h : aesInstruction (bytes, ast) with
    | none => simp [h] at projected
    | some inner =>
      have same : Op.core inner = op := by simpa [h] using projected
      subst op
      subst bytes
      exact core_retires board view even legal mem h


#print axioms caller_operands_retire
#print axioms wrapper_valid
end Crypto.BlsG2Mul.Standard.RISCV64
