import Proofs.BlsG1Mul.RISCVStandardSailImages
import Proofs.ModularAdd.RISCVSail

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open Crypto.X25519.Invert.RISCV64 (Op callerInstruction shift_retires)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem aes_operands_retire {m : Machine} {s : CPU} {ast : instruction} {op : Crypto.AES128CTR.RISCV64.Op}
    (board : ScalarBoard m) (view : StateAgrees m s) (even : s.pc.toNat % 2 = 0)
    (valid : Crypto.AES128CTR.RISCV64.validAES op = true) (mem : OperandMemory s (op.accesses s))
    (p : aesInstruction (op.width,ast) = some op) : RetiresTo m op.width ast (op.step s) := by
  generalize width : op.width = bytes at p ⊢
  unfold aesInstruction at p
  simp only at p
  split at p
  next imm b d =>
    obtain rfl := Option.some.inj p
    cases b with | Regidx b =>
      cases d with | Regidx d =>
        subst bytes
        let a := s.reg b + imm.signExtend 64
        have occurs : Access.read a .word ∈ (Crypto.AES128CTR.RISCV64.Op.loadUnsignedWord d b (imm.signExtend 64)).accesses s := by
          simp [Crypto.AES128CTR.RISCV64.Op.accesses,a]
        obtain ⟨place,alignment⟩ := mem.data occurs rfl
        have read := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp mem.permitted _ occurs)).2
        have next := board.of_system (SystemRegistersAgree.setNextPC m (s.advance 4).pc)
        exact aes_lwu_retires m s view d b imm next.bare (next.data (w := .word) alignment)
          (next.physical place alignment (.inl rfl)) (next.ordinary place).1 read
  next r d =>
    obtain rfl := Option.some.inj p
    cases r; cases d; subst bytes
    exact aes_seqz_retires m s view _ _
  next imm r d =>
    obtain rfl := Option.some.inj p
    cases r; cases d; subst bytes
    exact aes_xori_retires m s view _ _ _
  next imm r =>
    obtain rfl := Option.some.inj p
    cases r; subst bytes
    exact aes_bgez_retires m s view _ _ _ board.misa (by decide) (evenAddress_add even (beq_iff_eq.mp valid))
  next =>
    cases eq : polyInstruction (bytes,ast) with
    | none => simp [eq] at p
    | some inner =>
      have same : Crypto.AES128CTR.RISCV64.Op.core inner = op := by simpa [eq] using p
      subst op
      subst bytes
      exact polyOperand_retire board view even valid mem eq


theorem combined_operands_retire {m : Machine} {s : CPU} {ast : instruction} {op : Op}
    (board : ScalarBoard m) (view : StateAgrees m s) (even : s.pc.toNat % 2 = 0)
    (legal : combinedValid op = true) (mem : OperandMemory s (op.accesses s))
    (projected : callerInstruction (op.width,ast) = some op) : RetiresTo m op.width ast (op.step s) := by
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
    cases h : aesInstruction (bytes,ast) with
    | none => simp [h] at projected
    | some inner =>
      have same : Op.core inner = op := by simpa [h] using projected
      subst op
      subst bytes
      exact aes_operands_retire board view even legal mem h

#print axioms aes_operands_retire
#print axioms combined_operands_retire
end Crypto.BlsG1Mul.Standard.RISCV64
