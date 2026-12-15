import Reference.Secp256k1PointMul
import Reference.Secp256k1PointAffine

namespace Crypto.Secp256k1.PublicKey

open Crypto.Secp256k1.PointAdd (Montgomery)
open EthLib.Base.ByteOrder (ofBE toBE)

abbrev order := EthLib.Cryptography.Secp256k1.Fn.modulus

def scaled (x : Nat) : Montgomery :=
  PointAdd.ofResidue ((x * 2^256) % PointAdd.prime) (Nat.mod_lt _ (by decide +kernel))

/-- SEC 2 §2.4.1 coordinates of EthLib's secp256k1 generator in homogeneous form. -/
def generator : PointMul.Point :=
  ⟨scaled 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798,
   scaled 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8,
   scaled 1⟩

def valid (scalar : Nat) : Bool := decide (0 < scalar ∧ scalar < order)

def encode (xy : Nat × Nat) : Vector UInt8 33 :=
  (#v[UInt8.ofNat (2 + xy.2 % 2)] : Vector UInt8 1) ++ toBE 32 xy.1

def derive (scalar : Nat) : Option (Vector UInt8 33) :=
  if valid scalar then
    let q := PointMul.reference scalar generator
    some (encode (PointAffine.reference ⟨q.x, q.y, q.z⟩))
  else none

def reference (privateKey : Vector UInt8 32) : Option (Vector UInt8 33) :=
  derive (ofBE privateKey.toList)

end Crypto.Secp256k1.PublicKey
