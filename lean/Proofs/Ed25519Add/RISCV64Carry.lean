import Proofs.Ed25519Add.RISCV64Algebra
import Proofs.Ed25519Add.RISCV64Program

namespace Crypto.Ed25519.Add.RISCV64

open Crypto.X25519.Add
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305 (addWord addWord_add)
open Crypto.Poly1305.RISCV64 (Op execute carry_bit_right add_flag)

abbrev sumReg (i : Fin 4) : Reg := BitVec.ofNat 5 (13 + i.val)
def flagValue (carry : Bool) : Word := BitVec.ofNat 64 carry.toNat

set_option maxRecDepth 16384 in
set_option maxHeartbeats 9500000 in
theorem sum_word (s : CPU) (i : Fin 4) (off : Addr) (carry : Bool)
    (inputCarry : s.reg 29 = flagValue carry) :
    let di := sumReg i
    let out := execute (sumWord di off) s
    let value := addWord (s.reg di) (s.mem.read64 (s.reg 11 + off)) carry
    (out.reg di, out.reg 29) = (value.1, flagValue value.2) := by
  have distinct : ∀ j : Fin 4, sumReg j ≠ 0#5 ∧ sumReg j ≠ 5#5 ∧
      sumReg j ≠ 7#5 ∧ sumReg j ≠ 11#5 ∧ sumReg j ≠ 29#5 := by decide +kernel
  obtain ⟨z, t0, t2, a2, c⟩ := distinct i
  change s.reg 29#5 = flagValue carry at inputCarry
  simp (config := {decide := true}) [sumWord, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
    z, t0, t2, a2, c, Ne.symm t0, Ne.symm t2, Ne.symm a2, Ne.symm c, inputCarry]
  simpa [flagValue, BitVec.or_comm] using rv_add_word (s.reg (sumReg i)) (s.mem.read64 (s.reg 11#5 + off)) carry

private theorem bit_mask (carry : Bool) :
    (0#64 - flagValue carry) &&& 38#64 = mask38 carry := by
  cases carry <;> decide

set_option maxRecDepth 8192 in
theorem mask_effect (s : CPU) (carry : Bool) (value : s.reg 29 = flagValue carry) :
    (execute mask s).reg 29 = mask38 carry := by
  change s.reg 29#5 = flagValue carry at value
  have hz : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp (config := {decide := true}) [mask, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, value, hz]
  simpa using bit_mask carry

set_option maxRecDepth 8192 in
theorem fold_word (s : CPU) (i : Fin 4) :
    let di := sumReg i
    let out := execute (foldWord di) s
    let value := addWord (s.reg di) (s.reg 29) false
    (out.reg di, out.reg 29) = (value.1, flagValue value.2) := by
  have distinct : ∀ j : Fin 4, sumReg j ≠ 0#5 ∧ sumReg j ≠ 29#5 := by decide +kernel
  obtain ⟨z, c⟩ := distinct i
  simp (config := {decide := true}) [foldWord, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, z, c, Ne.symm c,
    flagValue, addWord_add]
  simpa using carry_bit_right (s.reg (sumReg i)) (s.reg 29#5)

end Crypto.Ed25519.Add.RISCV64
