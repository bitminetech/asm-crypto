import Reference.KzgValidateG1
import Proofs.BlsG1Uncompress.Arithmetic

namespace Crypto.KzgValidateG1

open BlsFpNeg (FieldElement modulus)
open BlsG1Neg (Point)
open BlsG1Uncompress (encodePoint)
open EthLib.Base (packBytes)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls (Fp G1 tailAllZero)
open EthLib.Cryptography.Kzg.Constants (G1_POINT_AT_INFINITY)

def isInfinity (bytes : FieldElement) : Prop :=
  bytes[0] = 0xc0 ∧ tailAllZero (packBytes bytes) 1 = true

private theorem infinityByte (i : Fin 48) :
    G1_POINT_AT_INFINITY[i.val] = if i.val = 0 then 0xc0 else 0 := by
  unfold G1_POINT_AT_INFINITY
  by_cases atHead : i.val = 0
  · simp [atHead]
  · have nz : i ≠ 0 := by intro e; exact atHead (congrArg Fin.val e)
    simp [Ne.symm atHead, nz]

private theorem tailZero_iff (bytes : FieldElement) :
    tailAllZero (packBytes bytes) 1 = true ↔
      ∀ i : Fin 48, i.val ≠ 0 → bytes[i.val] = 0 := by
  have size : (packBytes bytes).size = 48 := by simp [packBytes, ByteArray.size]
  unfold tailAllZero
  rw [Nat.all_eq_finRange_all, List.all_eq_true]
  constructor
  · intro all i h
    let j : Fin ((packBytes bytes).size - 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
    have found := all j (List.mem_finRange j)
    have index : 1 + j.val = i.val := by dsimp [j]; omega
    simpa [packBytes, index] using found
  · intro all i _
    have bound := i.isLt
    have fits : 1 + i.val < 48 := by omega
    have nz : 1 + i.val ≠ 0 := by omega
    simpa [packBytes] using all ⟨1 + i.val, fits⟩ nz

theorem isInfinity_iff {bytes : FieldElement} :
    isInfinity bytes ↔ bytes = G1_POINT_AT_INFINITY := by
  constructor
  · rintro ⟨head, tail⟩
    apply Vector.ext
    intro i bound
    have col := infinityByte ⟨i, bound⟩
    change G1_POINT_AT_INFINITY[i] = _ at col
    rw [col]
    by_cases hi : i = 0
    · subst i
      simpa using head
    · simpa [hi] using (tailZero_iff bytes).mp tail ⟨i, bound⟩ hi
  · rintro rfl
    constructor
    · exact infinityByte 0
    · apply (tailZero_iff _).mpr
      intro i nz
      simpa [nz] using infinityByte i

def nativeOne : FieldElement := toLE 48 (2 ^ 384 % modulus)

def infinityPoint : Point := ⟨nativeOne, nativeOne, toLE 48 0⟩

theorem infinity_encoding :
    encodePoint (G1.zero : G1 Fp) = infinityPoint := by
  have one : toLE 48 (BlsFp6Mul.fromFp Fp.one) = nativeOne := by decide +kernel
  have zero : toLE 48 (BlsFp6Mul.fromFp Fp.zero) = toLE 48 0 := by decide +kernel
  change Point.mk (toLE 48 (BlsFp6Mul.fromFp Fp.one)) (toLE 48 (BlsFp6Mul.fromFp Fp.one))
    (toLE 48 (BlsFp6Mul.fromFp Fp.zero)) = infinityPoint
  rw [one, zero]
  rfl

theorem reference_of_scan (bytes : FieldElement) [Decidable (isInfinity bytes)] :
    reference bytes = if isInfinity bytes then some infinityPoint
                      else BlsKeyValidatePoint.reference bytes := by
  split
  · next yes => rw [reference_infinity (isInfinity_iff.mp yes), infinity_encoding]
  · next no => exact reference_other (fun h => no (isInfinity_iff.mpr h))

end Crypto.KzgValidateG1
