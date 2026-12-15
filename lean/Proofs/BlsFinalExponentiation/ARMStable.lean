import Proofs.BlsFinalExponentiation.ARMResources

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

namespace Crypto.BlsFinalExponentiation.ARM64

open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp12Frobenius.ARM64.TableSnapshot (read64 read16 words)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {m n : Arm64.Memory} {base : Word}

def Fixed (m n : Arm64.Memory) (r : Region) : Prop :=
  ∀ p, r.Contains p → m.cells p = n.cells p

theorem field_fixed {r : Region} (ok : r.Valid) (stable : Fixed m n r) (room : 48 ≤ r.bytes) :
    readWords m r.base = readWords n r.base := by
  have valid : (Region.mk r.base 48).Valid := by
    have h : r.base.toNat + r.bytes ≤ 2^64 := ok
    change r.base.toNat + 48 ≤ 2^64
    omega
  apply Crypto.BlsFp2Mul.read_field_agree _ valid
  intro p hit
  exact stable p ⟨hit.1,lt_of_lt_of_le hit.2 (Nat.add_le_add_left room _)⟩

section
open Crypto.BlsFp12Frobenius Crypto.BlsFp12Frobenius.ARM64
open Crypto.BlsFp6Neg (fp2_bytes_agree)

theorem FrobeniusData.keep (h : FrobeniusData base n)
    (valid : ∀ i : Table, (i.region base).Valid)
    (same : ∀ i : Table, Fixed m n (i.region base)) : FrobeniusData base m := by
  have fit : (positions base).Valid := valid .positions
  have powersFit : (BlsFp12Mul.whole (powers base).base).Valid := valid .powers
  constructor
  · intro i
    exact (fp2_bytes_agree _ _ (lane_valid powersFit i)
      (fun p hit => same .powers p (lane_inside powersFit i p hit))).trans (h.tableWords i)
  · intro i
    have bound : 4 * i.val + 2 ≤ (positions base).bytes := by change _ ≤ 24; omega
    exact (read16 fit (same .positions) _ bound).trans (h.offsets i)
  · intro i
    have bound : 4 * i.val + 2 + 2 ≤ (positions base).bytes := by change _ ≤ 24; omega
    have eq : (positions base).base + BitVec.ofNat 64 (4 * i.val + 2) = positionAddr base i + 2#64 := by
      simp only [positionAddr, BitVec.ofNat_add, BitVec.add_assoc]
    rw [← eq, read16 fit (same .positions) _ bound, eq, h.degrees]
  · rw [words (r := negPool base) (valid .negPool) (same .negPool) 6 (by exact of_decide_eq_true rfl)]
    exact h.negValue
  · rw [words (r := constants base) (valid .modulus) (same .modulus) 6 (by exact of_decide_eq_true rfl)]
    exact h.modulusValue
  · exact (read64 (r := constants base) (valid .modulus) (same .modulus) 48 (by exact of_decide_eq_true rfl)).trans h.inverseValue
  · rw [words (r := squared base) (valid .squared) (same .squared) 12 (by exact of_decide_eq_true rfl)]
    exact h.squareValue

end

section
open Crypto.BlsFp12CyclotomicPow.ARM64 (constantRegion)

theorem PowerData.keep (h : PowerData base n)
    (valid : ∀ i, (constantRegion base i).Valid)
    (same : ∀ i, Fixed m n (constantRegion base i)) : PowerData base m := by
  constructor
  · intro i
    apply (field_fixed (valid (.scalar i)) (same _) _).trans (h.scalarMatch i)
    cases i <;> exact of_decide_eq_true rfl
  · intro i
    apply (field_fixed (valid (.product i)) (same _) _).trans (h.productMatch i)
    cases i with
    | multiply a => cases a <;> exact of_decide_eq_true rfl
    | rotate hi => cases hi <;> exact of_decide_eq_true rfl
    | _ => exact of_decide_eq_true rfl
  · exact (field_fixed (valid .squareModulus) (same _) (by exact of_decide_eq_true rfl)).trans h.squareMatch
  · unfold BlsFp12CyclotomicPow.ARM64.readWords
    rw [words (valid .one) (same .one) 6 (by exact of_decide_eq_true rfl)]
    exact h.oneValue
  · intro i
    let j : BlsFp12CyclotomicPow.ARM64.Constant := if i then .squareModulus else .multiplyModulus
    have size : (constantRegion base j).bytes = 56 := by unfold j; cases i <;> rfl
    change _ ∧ _ ∧ _
    have x := words (valid j) (same j) 6 (by rw [size]; decide)
    have y := read64 (valid j) (same j) 48 (by rw [size])
    exact ⟨(congrArg Crypto.Kzg.FrMul.pack x).trans (h.modulusValue i).1,
      y.trans (h.modulusValue i).2.1,(h.modulusValue i).2.2⟩
  · intro i
    let j : BlsFp12CyclotomicPow.ARM64.Constant := if i then .squareSquared else .multiplySquared
    have size : (constantRegion base j).bytes = 96 := by unfold j; cases i <;> rfl
    have x := words (valid j) (same j) 12 (by rw [size])
    exact (congrArg Crypto.Kzg.FrMul.pack x).trans (h.squaresValue i)

end

end Crypto.BlsFinalExponentiation.ARM64
