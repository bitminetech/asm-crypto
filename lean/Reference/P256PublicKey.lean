import Reference.P256PointMul
import Reference.P256PointAffine

namespace Crypto.P256.PublicKey

open EthLib.Cryptography.Secp256r1 (Montgomery)
open EthLib.Base.ByteOrder (ofBE toBE)

def order : Nat :=
  0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551

def generator : PointMul.Point :=
  ⟨Montgomery.ofFin 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296,
   Montgomery.ofFin 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5,
   Montgomery.ofFin 1⟩

def valid (scalar : Nat) : Bool := decide (0 < scalar ∧ scalar < order)

def encode (xy : Nat × Nat) : Vector UInt8 65 :=
  (#v[4] : Vector UInt8 1) ++ toBE 32 xy.1 ++ toBE 32 xy.2

def derive (scalar : Nat) : Option (Vector UInt8 65) :=
  if valid scalar then
    let q := PointMul.reference scalar generator
    some (encode (PointAffine.reference ⟨q.x, q.y, q.z⟩))
  else none

def reference (privateKey : Vector UInt8 32) : Option (Vector UInt8 65) :=
  derive (ofBE privateKey.toList)

end Crypto.P256.PublicKey
