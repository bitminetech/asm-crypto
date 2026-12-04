import Reference.KzgFrSub

namespace Crypto.Kzg.FrMul

open Crypto.Kzg.FrSub (ScalarBytes modulus)
open EthLib.Base.ByteOrder (ofLE toLE)

/-- The inverse of 2^256 modulo the BLS12-381 scalar modulus. -/
def radixInverse : Nat := 0x1bbe869330009d577204078a4f77266aab6fca8f09dc705f13f75b69fe75c040

/-- Montgomery multiplication of little-endian scalar residues. -/
def referenceValue (a b : Nat) : Nat := a * b * radixInverse % modulus

def referenceBytes (a b : ScalarBytes) : ScalarBytes := toLE 32 (referenceValue (ofLE a) (ofLE b))

end Crypto.Kzg.FrMul
