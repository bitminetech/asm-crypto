import Reference.X25519AddField
import EthLib.Cryptography.X25519

namespace Crypto.X25519.Add.Standard

open EthLib.Base.ByteOrder (ofLE)

/-- Internal field representatives use all 256 bits. RFC 7748's wire input
    decoder separately masks the top bit before interpreting a coordinate. -/
def fieldValue (a : FieldElement) : EthLib.Cryptography.X25519.Fp :=
  Fin.ofNat EthLib.Cryptography.X25519.modulus (ofLE a)

def statusReference : UInt64 := 0

theorem fieldAddition (a b out : FieldElement) (h : RepresentsSum a b out) :
    fieldValue out = fieldValue a + fieldValue b := by
  apply Fin.ext
  simpa [fieldValue, Fin.val_add, Nat.add_mod, RepresentsSum, sumReference] using h

end Crypto.X25519.Add.Standard
