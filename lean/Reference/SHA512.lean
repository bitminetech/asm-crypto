import Mathlib.Data.Nat.Sqrt

namespace Crypto.Reference

private def sha512Primes : Vector Nat 8 := #v[2, 3, 5, 7, 11, 13, 17, 19]

/-- FIPS 180-4 §5.3.5 takes the first 64 fractional bits of the square roots
of the first eight primes. The scaled root's integer part is discarded by ofNat. -/
def sha512InitialWord (i : Fin 8) : BitVec 64 :=
  BitVec.ofNat 64 (Nat.sqrt (sha512Primes.get i * 2 ^ 128))

/-- The initialized hash words, byte count, and successful return status.
The unused buffer has no reference value and the native contract preserves it. -/
def sha512Init : (Fin 8 → BitVec 64) × BitVec 64 × BitVec 64 :=
  (sha512InitialWord, 0#64, 0#64)

end Crypto.Reference
