import EthLib.Base.Proofs.ByteOrder

namespace Crypto.Kzg.FrSub

open EthLib.Base.ByteOrder (ofLE toLE)

abbrev ScalarBytes := Vector UInt8 32

/-- Scalar modulus of BLS12-381. -/
def modulus : Nat := 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

/-- Subtraction of canonical Montgomery residues yields the Montgomery residue of the difference. -/
def referenceBytes (left right : ScalarBytes) : ScalarBytes :=
  toLE 32 ((ofLE left + modulus - ofLE right) % modulus)

end Crypto.Kzg.FrSub
