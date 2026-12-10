import Proofs.BlsG1InSubgroup.Comparison
import Proofs.BlsFpPow.Storage
import Reference.BlsFpAdd
import Proofs.BlsFpNeg.Limbs

set_option maxHeartbeats 3000000
namespace Crypto.BlsG1InSubgroup
open Crypto.BlsFp6Mul (fromFp)
open Crypto.BlsFpMul (referenceValue)
open Crypto.BlsFpNeg (modulus)
open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp G1)
open EthLib.Cryptography.Montgomery (Limbs addLimbs_spec)
open scoped EthLib.Cryptography.Bls.Fp

private theorem encoded_sum (a b : Fp) : fromFp (a + b) = (fromFp a + fromFp b) % modulus := by
  change Limbs.val (EthLib.Cryptography.Montgomery.addCore a.limbs b.limbs Fp.params.pLimbs) = _
  rw [EthLib.Cryptography.Montgomery.addCore]
  exact addLimbs_spec Fp.params a.limbs b.limbs a.lt b.lt

private theorem encoded_injective : Function.Injective fromFp := by
  intro a b same
  cases a with
  | mk a ha =>
    cases b with
    | mk b hb =>
      have fibres : a = b := EthLib.Cryptography.Montgomery.Limbs.val_injective same
      cases fibres
      rfl

private theorem encoded_equal (a b : Fp) : (fromFp a == fromFp b) = FieldOps.beq a b := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq]
  change fromFp a = fromFp b ↔ a.beq b = true
  rw [Fp.beq_iff]
  exact ⟨fun h => encoded_injective h,congrArg fromFp⟩

theorem encoded_zero (a : Fp) : (fromFp a == 0) = FieldOps.isZero a := by
  have zero : fromFp (0 : Fp) = 0 := rfl
  rw [← zero,encoded_equal]
  apply Bool.eq_iff_iff.mpr
  change a.beq 0 = true ↔ a.isZero = true
  rw [Fp.beq_iff,Fp.isZero_iff]

theorem encoded_words_equal (a b : Crypto.BlsFpNeg.Words) (x y : Fp)
    (aValue : a.value = fromFp x) (bValue : b.value = fromFp y) :
    decide (a.value = b.value) = FieldOps.beq x y := by
  have eq : (a.value == b.value) = FieldOps.beq x y := by
    rw [aValue,bValue]
    exact encoded_equal x y
  simpa only [beq_iff_eq] using eq

theorem encoded_add_zero (a b : Crypto.BlsFpNeg.Words) (x y : Fp)
    (aValue : a.value = fromFp x) (bValue : b.value = fromFp y) :
    decide (Crypto.BlsFpAdd.reference a.bytes b.bytes = 0) = FieldOps.isZero (x+y) := by
  have value : Crypto.BlsFpAdd.reference a.bytes b.bytes = fromFp (x+y) := by
    unfold Crypto.BlsFpAdd.reference
    rw [Crypto.BlsFpNeg.ofLE_words,Crypto.BlsFpNeg.ofLE_words,aValue,bValue,← encoded_sum]
  rw [value]
  simpa only [beq_iff_eq] using encoded_zero (x+y)

/-- Values computed by the nine field multiplications and final addition. -/
def encodedComparison (p q : G1 Fp) : Bool :=
  let a := referenceValue (fromFp q.z) (fromFp q.z)
  let b := referenceValue (fromFp p.z) (fromFp p.z)
  let c := referenceValue (referenceValue (fromFp p.x) (fromFp G1.beta)) a
  let d := referenceValue (fromFp q.x) b
  let a3 := referenceValue a (fromFp q.z)
  let b3 := referenceValue b (fromFp p.z)
  let y1 := referenceValue (fromFp p.y) a3
  let y2 := referenceValue (fromFp q.y) b3
  p.isInfinity || (!q.isInfinity && (c == d) && ((y1+y2) % modulus == 0))

theorem encoded_comparison_eq (p q : G1 Fp) : encodedComparison p q = comparison p q := by
  unfold encodedComparison comparison
  simp only [← Crypto.BlsFpPow.encoded_product, ← encoded_sum, encoded_equal, encoded_zero]
  rw [mul_comm p.x G1.beta]
end Crypto.BlsG1InSubgroup
