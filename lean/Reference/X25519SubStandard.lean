import Reference.Curve25519Sub
import EthLib.Cryptography.X25519

namespace Crypto.X25519.Sub.Standard

open EthLib.Base.ByteOrder (ofLE toLE)
open Crypto.Reference.Curve25519Sub (FieldElement foldedDifference)

/-- The internal field encoding uses all 256 bits of each word. -/
def fieldValue (a : FieldElement) : EthLib.Cryptography.X25519.Fp :=
  Fin.ofNat EthLib.Cryptography.X25519.modulus (ofLE a)

def representative (a b : FieldElement) : Nat :=
  foldedDifference (ofLE a) (ofLE b)

def reference (a b : FieldElement) : FieldElement :=
  toLE 32 (representative a b)

def statusReference : UInt64 := 0

end Crypto.X25519.Sub.Standard
