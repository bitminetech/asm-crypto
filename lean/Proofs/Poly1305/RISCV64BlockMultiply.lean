import Proofs.Poly1305.RISCV64Emit
import Proofs.Poly1305.Multiply

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (Addr Reg CPU)

private def add (dst a b : Reg) (bytes : Nat) : Op := scalar (.add dst a b) bytes

def blockAdd : List Op :=
  [add 13#5 13#5 6#5 2,
   .sltu 28#5 13#5 6#5,
   add 14#5 14#5 7#5 2,
   .sltu 29#5 14#5 7#5,
   add 14#5 14#5 28#5 2,
   .sltu 30#5 14#5 28#5,
   scalar (.or 29#5 29#5 30#5) 4,
   add 15#5 15#5 29#5 2,
   scalar (.load .double 30#5 2#5 16#64) 2,
   add 15#5 15#5 30#5 2]

def blockMultiply : List Op :=
  [.mul false 6#5 13#5 16#5,
   .mul true 7#5 13#5 16#5,
   .mul false 28#5 14#5 5#5,
   .mul true 29#5 14#5 5#5,
   add 6#5 6#5 28#5 2,
   .sltu 28#5 6#5 28#5,
   add 7#5 7#5 29#5 2,
   add 7#5 7#5 28#5 2,
   .mul false 28#5 13#5 17#5,
   .mul true 29#5 13#5 17#5,
   .mul false 30#5 14#5 16#5,
   .mul true 31#5 14#5 16#5,
   add 28#5 28#5 30#5 2,
   .sltu 30#5 28#5 30#5,
   add 29#5 29#5 31#5 2,
   add 29#5 29#5 30#5 2,
   .mul false 30#5 15#5 5#5,
   add 28#5 28#5 30#5 2,
   .sltu 30#5 28#5 30#5,
   add 29#5 29#5 30#5 2,
   .mul false 15#5 15#5 16#5,
   add 28#5 28#5 7#5 2,
   .sltu 7#5 28#5 7#5,
   add 29#5 29#5 7#5 2,
   add 15#5 15#5 29#5 2]

def blockFold : List Op :=
  [scalar (.andi 30#5 15#5 (-4#64)) 4,
   scalar (.srli 31#5 15#5 2#6) 4,
   add 30#5 30#5 31#5 2,
   scalar (.andi 15#5 15#5 3#64) 2,
   add 13#5 6#5 30#5 4,
   .sltu 31#5 13#5 30#5,
   add 14#5 28#5 31#5 4,
   .sltu 31#5 14#5 31#5,
   add 15#5 15#5 31#5 2]

theorem block_arithmetic_decoded :
    ((blocksInstructions.drop 26).take 44).mapM decodeChunk = some (blockAdd ++ blockMultiply ++ blockFold) := by
  decide +kernel

private theorem carry_or (a b : Word) (input : Bool) :
    BitVec.ofNat 64 (addWord a b false).2.toNat |||
      BitVec.ofNat 64 (addWord (a + b) (BitVec.ofNat 64 input.toNat) false).2.toNat =
    BitVec.ofNat 64 (addWord a b input).2.toNat := by
  have low := addWord_value a b false
  have high := addWord_value (a + b) (BitVec.ofNat 64 input.toNat) false
  have both := addWord_value a b input
  rw [addWord_add] at low high
  rw [addWord_result] at both
  have data : (BitVec.ofNat 64 input.toNat).toNat = input.toNat := by cases input <;> decide
  rw [data] at high
  cases lo : (addWord a b false).2 <;>
    cases hi : (addWord (a + b) (BitVec.ofNat 64 input.toNat) false).2 <;>
    cases carry : (addWord a b input).2 <;>
    simp only [lo, hi, carry, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one,
      Nat.add_zero] at low high both ⊢
  all_goals first | rfl | (have pos := radix_positive; omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6600000 in
theorem block_add (s : CPU) (pad : Bool) (bit : s.mem.read64 (s.reg 2#5 + 16#64) = BitVec.ofNat 64 pad.toNat) :
    let out := execute blockAdd s
    let next := addBlock (s.reg 13#5) (s.reg 14#5) (s.reg 15#5) (s.reg 6#5) (s.reg 7#5) pad
    out.reg 13#5 = next.1 ∧ out.reg 14#5 = next.2.1 ∧ out.reg 15#5 = next.2.2 ∧
      out.reg 16#5 = s.reg 16#5 ∧ out.reg 17#5 = s.reg 17#5 ∧ out.reg 5#5 = s.reg 5#5 := by
  simp (config := {decide := true}) [blockAdd, execute, add, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
    -BitVec.toNat_add, -BitVec.toNat_ofNat, -BitVec.toNat_and, -BitVec.toNat_ushiftRight]
  rw [bit]
  simp only [carry_bit_right, carry_or, addBlock, addWord_result, addWord_add, Bool.toNat_false, BitVec.add_zero]
  simp only [true_and]
  ac_rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 11000000 in
theorem block_multiply (s : CPU) :
    let out := execute blockMultiply s
    let product := columns (s.reg 13#5) (s.reg 14#5) (s.reg 15#5) (s.reg 16#5) (s.reg 17#5) (s.reg 5#5)
    out.reg 6#5 = product.1 ∧ out.reg 28#5 = product.2.1 ∧ out.reg 15#5 = product.2.2 := by
  simp (config := {decide := true}) [blockMultiply, execute, add, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    -BitVec.toNat_add, -BitVec.toNat_ofNat, -BitVec.toNat_and, -BitVec.toNat_ushiftRight]
  simp only [carry_bit_right, columns, addPair, addWord_result, addWord_add, Bool.toNat_false, BitVec.add_zero,
    mulLow, mulWords, radix, and_self]
  exact ⟨trivial, rfl, rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4800000 in
theorem block_fold (s : CPU) :
    let out := execute blockFold s
    let result := foldColumn (s.reg 6#5) (s.reg 28#5) (s.reg 15#5)
    out.reg 13#5 = result.1 ∧ out.reg 14#5 = result.2.1 ∧ out.reg 15#5 = result.2.2 := by
  simp (config := {decide := true}) [blockFold, execute, add, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    -BitVec.toNat_add, -BitVec.toNat_ofNat, -BitVec.toNat_and, -BitVec.toNat_ushiftRight]
  simp only [carry_bit_right, add_flag, foldColumn, addWord_result, addWord_add, Bool.toNat_false, BitVec.add_zero,
    and_self]

theorem block_arithmetic (s : CPU) (pad : Bool) (bit : s.mem.read64 (s.reg 2#5 + 16#64) = BitVec.ofNat 64 pad.toNat)
    (r0 : (s.reg 16#5).toNat < 2 ^ 60) (r1 : (s.reg 17#5).toNat < 2 ^ 60)
    (scale : (s.reg 5#5).toNat = (s.reg 17#5).toNat + (s.reg 17#5).toNat / 4)
    (bounded : accValue (s.reg 13#5) (s.reg 14#5) (s.reg 15#5) < 4 * radix ^ 2 + radix) :
    let out := execute (blockAdd ++ blockMultiply ++ blockFold) s
    accValue (out.reg 13#5) (out.reg 14#5) (out.reg 15#5) =
      foldedStep (s.reg 16#5).toNat (s.reg 17#5).toNat (accValue (s.reg 13#5) (s.reg 14#5) (s.reg 15#5))
        (packWords (s.reg 6#5) (s.reg 7#5)) pad := by
  obtain ⟨low, mid, hi, key0, key1, scaled⟩ := block_add s pad bit
  obtain ⟨p0, p1, p2⟩ := block_multiply (execute blockAdd s)
  obtain ⟨a0, a1, a2⟩ := block_fold (execute blockMultiply (execute blockAdd s))
  simp only [execute_append]
  rw [a0, a1, a2, p0, p1, p2, low, mid, hi, key0, key1, scaled]
  exact foldedStep_words _ _ _ _ _ _ _ _ pad r0 r1 scale bounded

end Crypto.Poly1305.RISCV64
