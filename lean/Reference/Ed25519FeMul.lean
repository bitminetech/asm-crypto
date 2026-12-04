import Reference.X25519Mul

namespace Crypto.Ed25519.FeMul

open Crypto.X25519.Add (FieldElement modulus)
open EthLib.Base.ByteOrder (ofLE)

def productReference (a b : FieldElement) : Nat := (ofLE a * ofLE b) % modulus

theorem productReference_eq (a b : FieldElement) :
    productReference a b = Crypto.X25519.Mul.productReference a b := rfl

end Crypto.Ed25519.FeMul
