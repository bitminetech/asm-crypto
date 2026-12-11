import Mathlib.Data.Nat.Sqrt
import EthLib.Cryptography.Hash.Sha512

namespace Crypto.Reference

private def sha512Primes : Vector Nat 8 := #v[2, 3, 5, 7, 11, 13, 17, 19]

/-- FIPS 180-4 §5.3.5 takes the first 64 fractional bits of the square roots
of the first eight primes. The scaled root's integer part is discarded by ofNat. -/
def sha512InitialWord (i : Fin 8) : BitVec 64 :=
  BitVec.ofNat 64 (Nat.sqrt (sha512Primes.get i * 2 ^ 128))

/-- The FIPS construction yields exactly the IV of the pinned EthLib implementation. -/
theorem sha512InitialWord_eq_ethlib (i : Fin 8) :
    sha512InitialWord i = (EthLib.Cryptography.Hash.Sha512.IV.get i).toBitVec := by
  revert i
  decide +kernel

/-- Reassembling the eight FIPS words yields EthLib's initial working state. -/
theorem sha512Initial_eq_ethlib :
    (⟨UInt64.ofBitVec (sha512InitialWord 0), UInt64.ofBitVec (sha512InitialWord 1),
      UInt64.ofBitVec (sha512InitialWord 2), UInt64.ofBitVec (sha512InitialWord 3),
      UInt64.ofBitVec (sha512InitialWord 4), UInt64.ofBitVec (sha512InitialWord 5),
      UInt64.ofBitVec (sha512InitialWord 6), UInt64.ofBitVec (sha512InitialWord 7)⟩ :
      EthLib.Cryptography.Hash.Sha512.State) = EthLib.Cryptography.Hash.Sha512.initial := by
  unfold EthLib.Cryptography.Hash.Sha512.initial
  simp only [sha512InitialWord_eq_ethlib]
  rfl

/-- The initialized hash words, byte count, and successful return status.
The unused buffer has no reference value and the native contract preserves it. -/
def sha512Init : (Fin 8 → BitVec 64) × BitVec 64 × BitVec 64 :=
  (sha512InitialWord, 0#64, 0#64)

end Crypto.Reference
