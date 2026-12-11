import Proofs.X25519MulStandard.RISCV64Program
import Proofs.X25519Mul.Columns
import Proofs.X25519Add.RISCV64Carry

namespace Crypto.X25519.Mul.Standard.RISCV64


open Crypto.RISCV64 (CPU Reg)
open Crypto.Poly1305 (addWord addWord_add mulWords mulWords_value)
open Crypto.Poly1305.RISCV64 (Op execute add_flag carry_bit_right)
open Crypto.X25519.Add (Word B)
open Crypto.X25519.Add.RISCV64 (scalar flagValue)

private theorem high_product_bound (a b : Word) : (mulWords a b).2.toNat < B - 1 := by
  have aFit := a.isLt
  have bFit := b.isLt
  have product : a.toNat * b.toNat ≤ (B - 1) * (B - 1) :=
    Nat.mul_le_mul (by simpa [B] using Nat.le_pred_of_lt aFit) (by simpa [B] using Nat.le_pred_of_lt bFit)
  have value := mulWords_value a b
  change (mulWords a b).1.toNat + B * (mulWords a b).2.toNat = a.toNat * b.toNat at value
  simp only [B, Nat.reducePow, Nat.reduceSub, Nat.reduceMul] at product value ⊢
  omega

private theorem add_precarry (a b : Word) (c : Bool) (bFit : b.toNat < B - 1) :
    addWord a (b + flagValue c) false = addWord a b c := by
  have digit : (flagValue c).toNat = c.toNat := by cases c <;> decide
  have flagSmall : c.toNat ≤ 1 := by cases c <;> decide
  have fits : b.toNat + (flagValue c).toNat < 2 ^ 64 := by rw [digit]; simp only [B] at bFit; omega
  simp only [addWord, BitVec.toNat_add_of_lt fits, digit, Bool.toNat_false, Nat.add_zero, Nat.add_assoc]

private theorem low_as_word (a b : Word) :
    BitVec.ofNat 64 (a.toNat * b.toNat) = (mulWords a b).1 := by
  apply BitVec.eq_of_toNat_eq
  simp [mulWords]

def readAccumulator (s : CPU) : Accumulator := ⟨s.reg 29, s.reg 30, s.reg 31⟩

def leftOperands : List Reg := [13,14,15,16]

def rightOperands : List Reg := [17,10,11,28]

def machineAccumulator (x : Accumulator) (a b : Word) : Accumulator :=
  let p := mulWords a b
  let low := addWord x.low p.1 false
  let middle := addWord x.middle (p.2 + flagValue low.2) false
  ⟨low.1, middle.1, x.high + flagValue middle.2⟩

theorem machine_accumulator_exact (x : Accumulator) (a b : Word) :
    machineAccumulator x a b = (accumulate x a b).1 := by
  simp only [machineAccumulator, accumulate, add_precarry _ _ _ (high_product_bound a b)]
  rw [← add_flag]
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem multiply_accumulate_effect (s : CPU) (a b : Reg)
    (ha : a ∈ leftOperands) (hb : b ∈ rightOperands) :
    readAccumulator (execute (multiplyAccumulate a b) s) =
      (accumulate (readAccumulator s) (s.reg a) (s.reg b)).1 := by
  rw [← machine_accumulator_exact]
  have aZero : a ≠ 0 := by
    simp only [leftOperands, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> decide
  have bZero : b ≠ 0 := by
    simp only [rightOperands, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> decide
  have preserved : b ≠ 5 := by
    simp only [rightOperands, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> decide
  have alsoPreserved : a ≠ 5 := by
    simp only [leftOperands, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> decide
  have low (x y : Word) : BitVec.ofNat 64 (x.toNat * y.toNat) = (mulWords x y).1 := low_as_word x y
  have high (x y : Word) : BitVec.ofNat 64 (x.toNat * y.toNat / 2 ^ 64) = (mulWords x y).2 := rfl
  simp only [multiplyAccumulate, add, scalar, execute, List.foldl_cons, List.foldl_nil, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put, readAccumulator, machineAccumulator,
    Bool.false_eq_true, if_false, if_true, aZero, bZero, preserved, alsoPreserved]
  simp (config := {decide := true}) only [low, high, addWord_add, flagValue, if_false]
  let p := mulWords (s.reg a) (s.reg b)
  have loBit : (if (s.reg 29 + p.1).toNat < p.1.toNat then (1 : Word) else 0) =
      flagValue (addWord (s.reg 29) p.1 false).2 := carry_bit_right _ _
  rw [loBit]
  let hi := p.2 + flagValue (addWord (s.reg 29) p.1 false).2
  have hiBit : (if (s.reg 30 + hi).toNat < hi.toNat then (1 : Word) else 0) =
      flagValue (addWord (s.reg 30) hi false).2 := carry_bit_right _ _
  rw [hiBit]
  rfl

end Crypto.X25519.Mul.Standard.RISCV64
