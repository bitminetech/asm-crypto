import Reference.KzgFrMul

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

end Crypto.Kzg.FrFromDigest
