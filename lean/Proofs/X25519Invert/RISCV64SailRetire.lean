import Proofs.X25519Invert.RISCV64Shift
import Proofs.RISCV64.SailOperandProof
import Proofs.RISCV64.SailExtensions

namespace Crypto.X25519.Invert.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort

def valid : Op → Bool
  | .core (.core op) => validPoly op
  | .core (.branchNonnegative _ d) => d.toNat % 2 == 0
  | .core _ => false
  | .shiftRight .. => true

theorem shift_retires (m : Machine) (s : CPU) (view : StateAgrees m s)
    (dst src count : Crypto.RISCV64.Reg) :
    RetiresTo m 4 (.RTYPE (.Regidx count, .Regidx src, .Regidx dst, .SRL))
      ((Op.shiftRight dst src count).step s) := by
  let next := setNextPC m (s.advance 4).pc
  have run := sail_shift_right next s (view.regs.next _) dst src count
  exact retireGpr_to m s view 4 _ dst _ run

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

private theorem caller_operands_retire {m : Machine} {s : CPU} {ast : LeanRV64D.instruction} {op : Op}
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

theorem operands_retire {m : Machine} {s : CPU} {ast : LeanRV64D.instruction} {op : Op}
    (board : ScalarBoard m) (view : StateAgrees m s) (even : s.pc.toNat % 2 = 0)
    (legal : valid op = true) (mem : OperandMemory s (op.accesses s))
    (projected : instruction (op.width, ast) = some op) : RetiresTo m op.width ast (op.step s) := by
  unfold instruction at projected
  split at projected
  next inner h =>
    have same : Op.core (.core inner) = op := Option.some.inj projected
    subst op
    exact polyOperand_retire board view even legal mem h
  next => exact caller_operands_retire board view even legal mem projected

end Crypto.X25519.Invert.RISCV64
