import Proofs.Ed25519PublicKey.RISCV64PublicKeyOperands
import Proofs.Ed25519PublicKey.RISCV64CalleeABI

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64

private theorem expandCall_stack (s : CPU) : (execute publicKeyExpandCall s).reg 2#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [execute, publicKeyExpandCall, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg]

private theorem multiplyCall_stack (s : CPU) : (execute publicKeyMultiplyCall s).reg 2#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [execute, publicKeyMultiplyCall, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg]

attribute [local irreducible] execute publicKeyExpanded

theorem publicKeyExpand_entryStack (s : CPU) : (publicKeyExpandEntry s).reg 2#5 = reservedStack s 192 := by
  have same := expandCall_stack (publicKeySaved s)
  change (publicKeyExpandEntry s).reg 2#5 = (publicKeySaved s).reg 2#5 at same
  rw [same, CPU.reg, show (publicKeySaved s).regs = _ from (caller_enter_execution s 192).1]
  change (s.put 2#5 (reservedStack s 192)).reg 2#5 = reservedStack s 192
  simp (config := {decide := true}) [Crypto.RISCV64.reg_put]

theorem publicKeyMultiply_entryStack (s : CPU) :
    (publicKeyMultiplyEntry s).reg 2#5 = (publicKeyExpanded s).reg 2#5 :=
  multiplyCall_stack (publicKeyExpanded s)

private theorem stackOffset (sp off n : BitVec 64) :
    sp + off - (sp - n) = n + off := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc
    _ = (sp + -sp) + (n + off) := by ac_rfl
    _ = _ := by rw [BitVec.add_neg_eq_sub, BitVec.sub_self, BitVec.zero_add]

private theorem stackOffsetShifted (sp off : BitVec 64) :
    sp + off - (sp - 496#64 + 256#64) = 240#64 + off := by
  have base : sp - 496#64 + 256#64 = sp - 240#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  rw [base, stackOffset]

private theorem scalarEntryGeometry (sp : BitVec 64) (j : Fin 32) :
    128 ≤ (sp + BitVec.ofNat 64 j.val - (sp - 496#64)).toNat ∧
    128 ≤ (sp + BitVec.ofNat 64 j.val - (sp - 496#64 + 256#64)).toNat ∧
    104 ≤ (sp + BitVec.ofNat 64 j.val - (sp - 112#64)).toNat := by
  rw [stackOffset, stackOffsetShifted, stackOffset]
  exact (show ∀ k : Fin 32, 128 ≤ (496#64 + BitVec.ofNat 64 k.val).toNat ∧
    128 ≤ (240#64 + BitVec.ofNat 64 k.val).toNat ∧ 104 ≤ (112#64 + BitVec.ofNat 64 k.val).toNat by decide +kernel) j

attribute [local irreducible] publicKeyMultiplyEntry

theorem publicKeyMultiply_scalarEntry (s : CPU) (j : Fin 32) :
    let call := publicKeyMultiplyEntry s
    let addr := scalarByteAddr s j
    128 ≤ (addr - reservedStack call 384).toNat ∧
      128 ≤ (addr - (reservedStack call 384 + 256#64)).toNat ∧
      104 ≤ (addr - savedBase call).toNat := by
  change 128 ≤ (scalarByteAddr s j - reservedStack (publicKeyMultiplyEntry s) 384).toNat ∧
    128 ≤ (scalarByteAddr s j - (reservedStack (publicKeyMultiplyEntry s) 384 + 256#64)).toNat ∧
    104 ≤ (scalarByteAddr s j - savedBase (publicKeyMultiplyEntry s)).toNat
  unfold scalarByteAddr reservedStack savedBase
  rw [(publicKeyMultiply_callArgs s).2.1, publicKeyMultiply_entryStack]
  exact scalarEntryGeometry ((publicKeyExpanded s).reg 2#5) j

end Crypto.Ed25519.PublicKey.RISCV64
