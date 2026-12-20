import Proofs.KzgVerifyBlobKzgProofBatch.Result
import Proofs.KzgFrInverse.Scalar
import Proofs.KzgVerifyImpl.Scalar
import Reference.KzgFrToBytes

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1800000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch

open Crypto.Kzg.FrInverse (encode decode encodeValue decodeValue decode_encodeValue
  encode_decodeValue encoded_canonical encode_mul)
open Crypto.Kzg.FrSub (ScalarBytes)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE toLE_ofLE)
open EthLib.Cryptography.Bls (Fr G1)
open EthLib.Cryptography.Kzg (computePowersAux computePowers length_computePowersAux
  size_computePowers blsFieldToBytes)

theorem read_encode (x : Fr) : ofLE (encode x) = encodeValue x := by
  rw [encode,ofLE_toLE,Nat.mod_eq_of_lt ((encoded_canonical x).trans (by decide))]

theorem decoded (x : Fr) : decode (encode x) = x := by
  rw [decode,read_encode,decode_encodeValue]

theorem serialized (x : Fr) : FrToBytes.referenceBytes (encode x) = blsFieldToBytes x := by
  have bytes := FrToBytes.reference_layout (encode x)
  rw [decoded] at bytes
  exact Vector.toArray_inj.mp (Array.toList_inj.mp bytes)

theorem multiplied (x y : Fr) :
    FrMul.referenceBytes (encode x) (encode y) = encode (x*y) := by
  rw [FrMul.referenceBytes,read_encode,read_encode,encode_mul]
  rfl

theorem scalar_for_generator {x : Fr} {t : ScalarBytes}
    (neg : KzgFrNeg.Result (encode x) t) :
    t = encode (-x) ∧ ofLE (FrCanonical.referenceBytes t) = (-x).val := by
  have read := VerifyImpl.negated neg
  rw [decoded] at read
  have valid := KzgFrNeg.result_canonical neg
  refine ⟨?_,by rw [VerifyImpl.scalar neg,decoded]⟩
  rw [← read,encode,decode,encode_decodeValue _ valid,toLE_ofLE]

private theorem powers_next (r a : Fr) (n i : Nat) (hi : i+1 < n) :
    (computePowersAux r a n)[i+1]'(by simp;omega) =
      (computePowersAux r a n)[i]'(by simp;omega) * r := by
  induction i generalizing n a with
  | zero =>
    match n with
    | 0 | 1 => omega
    | _+2 => rfl
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n => exact ih (a*r) n (by omega)

def power (r : Fr) (n i : Nat) (hi : i < n) :=
  (computePowers r n)[i]'(by rwa [size_computePowers])

theorem first_power (r : Fr) (n : Nat) (pos : 0 < n) : power r n 0 pos = Fr.one := by
  cases n
  · omega
  · rfl

theorem step_power (r : Fr) (n i : Nat) (hi : i+1 < n) :
    FrMul.referenceBytes (encode (power r n i (by omega))) (encode r) =
      encode (power r n (i+1) hi) := by
  rw [multiplied]
  unfold power computePowers
  simp only [List.getElem_toArray,powers_next r Fr.one n i hi]

/-- The powers loop initializes element zero only for nonempty batches.
Each subsequent product consumes the previous stored Montgomery value. -/
theorem power_array {r : Fr} {n : Nat} (words : Nat → ScalarBytes)
    (first : 0 < n → words 0 = encode Fr.one)
    (next : ∀ i, i+1 < n → words (i+1) = FrMul.referenceBytes (words i) (encode r)) :
    ∀ i (hi : i < n), words i = encode (power r n i hi) := by
  intro i hi
  induction i with
  | zero => rw [first hi,first_power]
  | succ i ih => rw [next i hi,ih (by omega),step_power r n i hi]

theorem product_at {r : Fr} {n : Nat} {zs : Array Fr} (hz : zs.size = n)
    (i : Nat) (hi : i < n) :
    FrMul.referenceBytes (encode (zs[i]'(by omega))) (encode (power r n i hi)) =
      encode ((Array.zipWith (· * ·) zs (computePowers r n))[i]'(by simp [hz,hi])) := by
  rw [multiplied,Array.getElem_zipWith]
  rfl

theorem difference_at {n : Nat} {cg : Array Point} {ys : Array Fr}
    (hc : cg.size = n) (hy : ys.size = n) (i : Nat) (hi : i < n)
    {t : ScalarBytes} (neg : KzgFrNeg.Result (encode (ys[i]'(by omega))) t) :
    G1.add (cg[i]'(by omega)) (G1.mul G1.generator (Fr.ofNat (ofLE (FrCanonical.referenceBytes t)))) =
      (Array.zipWith (fun c y => G1.add c (G1.mul G1.generator (-y))) cg ys)[i]'(by simp [hc,hy,hi]) := by
  have raw (x : Fr) : Fr.ofNat x.val = x := Fr.val_injective (Fr.val_ofNat_of_lt (Fr.val_lt x))
  rw [(scalar_for_generator neg).2,raw,Array.getElem_zipWith]

#print axioms read_encode
#print axioms decoded
#print axioms serialized
#print axioms multiplied
#print axioms scalar_for_generator
#print axioms first_power
#print axioms step_power
#print axioms power_array
#print axioms product_at
#print axioms difference_at
end Crypto.Kzg.VerifyBlobKzgProofBatch
