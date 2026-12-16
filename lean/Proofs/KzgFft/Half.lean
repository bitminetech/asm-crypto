import Proofs.KzgFft.Transform

namespace Crypto.Kzg.Fft
open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (decodeValue encodeValue)

/-- The high limb of a half-scale factor is 1 shifted left by 63 - k.
    Adding this residue to itself reduces modulo Fr even for n = 2. -/
def half (k : Nat) := decodeValue (2 ^ (255-k))
def scale (k : Nat) := (Fr.ofNat (2^k)).inverse

theorem half_value {k : Nat} (hk : 1 ≤ k) :
    encodeValue (half k) = 2^(255-k) := by
  apply FrInverse.encode_decodeValue
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show 255-k ≤ 254 by omega))
    (by decide +kernel : 2^254 < FrSub.modulus)

theorem width_bound {k : Nat} (fit : 2^k * 32 < 2^64) : k < 59 := by
  by_contra! ge
  have := Nat.pow_le_pow_right (n := 2) (by decide) ge
  omega

end Crypto.Kzg.Fft
