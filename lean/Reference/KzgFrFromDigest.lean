import Reference.KzgFrInverse

namespace Crypto.Kzg.FrFromDigest

open Crypto.Kzg.FrSub (ScalarBytes modulus)
open EthLib.Base.ByteOrder (ofBE ofBE_lt toLE)

/-- Decode the digest as a big-endian integer and encode its residue in Montgomery form. -/
def digestValue (digest : ScalarBytes) : Nat := ofBE digest.toList

def referenceValue (digest : ScalarBytes) : Nat := digestValue digest * 2 ^ 256 % modulus

def referenceBytes (digest : ScalarBytes) : ScalarBytes := toLE 32 (referenceValue digest)

/-- Montgomery multiplier carried in the read-only BLS scalar record. -/
def radixSquared : Nat := 2 ^ 512 % modulus

theorem radix_squared_canonical : radixSquared < modulus := by decide +kernel

theorem digest_fits (digest : ScalarBytes) : digestValue digest < 2 ^ 256 := by
  simpa [digestValue] using ofBE_lt digest.toList

theorem reference_mul (digest : ScalarBytes) :
    Crypto.Kzg.FrMul.referenceValue (digestValue digest) radixSquared = referenceValue digest := by
  have bridge : radixSquared * Crypto.Kzg.FrMul.radixInverse % modulus = 2 ^ 256 % modulus := by
    decide +kernel
  unfold Crypto.Kzg.FrMul.referenceValue referenceValue
  rw [Nat.mul_assoc, Nat.mul_mod (digestValue digest) (radixSquared * Crypto.Kzg.FrMul.radixInverse), bridge,
    ← Nat.mul_mod]

open EthLib.Cryptography.Bls (Fr)
open EthLib.Base.ByteOrder (ofLE ofLE_toLE)
open Crypto.Kzg.FrInverse (decode decodeValue radix_inverse)

theorem reference_canonical (digest : ScalarBytes) : ofLE (referenceBytes digest) < modulus := by
  have range : referenceValue digest < modulus := Nat.mod_lt _ (by decide)
  rw [referenceBytes, ofLE_toLE, Nat.mod_eq_of_lt (range.trans (by decide : modulus < 256 ^ 32))]
  exact range

theorem decode_reference (digest : ScalarBytes) : decode (referenceBytes digest) = Fr.ofNat (digestValue digest) := by
  have range : referenceValue digest < modulus := Nat.mod_lt _ (by decide)
  have encoded : ofLE (referenceBytes digest) = referenceValue digest := by
    rw [referenceBytes, ofLE_toLE, Nat.mod_eq_of_lt (range.trans (by decide : modulus < 256 ^ 32))]
  unfold decode decodeValue
  rw [encoded, referenceValue, Nat.mod_mul_mod, Nat.mul_assoc,
    Nat.mul_mod (digestValue digest),
    show 2 ^ 256 * Crypto.Kzg.FrMul.radixInverse % modulus = 1 from radix_inverse,
    Nat.mul_one, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  apply Fr.ext
  simp only [Fr.val_ofNat, Crypto.Kzg.FrInverse.modulus_agrees, Nat.mod_mod]

theorem decode_hash32 (data : ByteArray) :
    decode (referenceBytes (EthLib.Cryptography.Hash.Sha256.hash32 data)) = Fr.hashToBlsField data := by
  rw [decode_reference]
  rfl

def PinnedResult (digest : ScalarBytes) (status : BitVec 64) (bytes : ScalarBytes) : Prop :=
  status = 0 ∧ ofLE bytes < modulus ∧ decode bytes = Fr.ofNat (digestValue digest)

theorem pinned_result (digest : ScalarBytes) : PinnedResult digest 0 (referenceBytes digest) :=
  ⟨rfl, reference_canonical digest, decode_reference digest⟩

end Crypto.Kzg.FrFromDigest
