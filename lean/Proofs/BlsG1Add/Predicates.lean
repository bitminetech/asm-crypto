import Proofs.BlsG1Add.Select
import Proofs.BlsFpNeg.Limbs

set_option autoImplicit false

namespace Crypto.BlsG1Add

open Crypto.BlsFpNeg (Words)

def xorWords (a b : Words) : Words :=
  ⟨a.w0 ^^^ b.w0, a.w1 ^^^ b.w1, a.w2 ^^^ b.w2, a.w3 ^^^ b.w3, a.w4 ^^^ b.w4, a.w5 ^^^ b.w5⟩

theorem words_injective : Function.Injective Words.value := by
  intro a b h
  have a0 := a.w0.isLt
  have a1 := a.w1.isLt
  have a2 := a.w2.isLt
  have a3 := a.w3.isLt
  have a4 := a.w4.isLt
  have a5 := a.w5.isLt
  have b0 := b.w0.isLt
  have b1 := b.w1.isLt
  have b2 := b.w2.isLt
  have b3 := b.w3.isLt
  have b4 := b.w4.isLt
  have b5 := b.w5.isLt
  simp only [Words.value, Crypto.X25519.Add.B, Nat.reducePow] at h
  have h0 : a.w0 = b.w0 := BitVec.eq_of_toNat_eq (by omega)
  have h1 : a.w1 = b.w1 := BitVec.eq_of_toNat_eq (by omega)
  have h2 : a.w2 = b.w2 := BitVec.eq_of_toNat_eq (by omega)
  have h3 : a.w3 = b.w3 := BitVec.eq_of_toNat_eq (by omega)
  have h4 : a.w4 = b.w4 := BitVec.eq_of_toNat_eq (by omega)
  have h5 : a.w5 = b.w5 := BitVec.eq_of_toNat_eq (by omega)
  cases a
  cases b
  simp_all

theorem equality_reduce (a b : Words) :
    ((xorWords a b).orReduce == 0) = (a.value == b.value) := by
  have xorZero (x y : Word) : x ^^^ y = 0 ↔ x = y := BitVec.xor_eq_zero_iff
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  simp only [xorWords, Words.orReduce, BitVec.or_eq_zero_iff, xorZero]
  constructor
  · intro all
    cases a
    cases b
    simp_all
  · intro same
    rw [words_injective same]
    simp

theorem zero_reduce (a : Words) : (a.orReduce == 0) = (a.value == 0) := by
  let zero : Words := ⟨0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩
  have v : zero.value = 0 := by decide +kernel
  simpa only [xorWords, zero, BitVec.xor_zero, v, Words.orReduce] using equality_reduce a zero

end Crypto.BlsG1Add
