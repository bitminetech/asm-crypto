import Reference.Secp256k1LiftX

namespace Crypto.Secp256k1.ECDH

open EthLib.Cryptography.Secp256k1 (Point Fn)
open EthLib.Base.ByteOrder (ofBE toBE)

inductive Outcome where
  | invalidPeer
  | invalidScalar
  | shared (bytes : Vector UInt8 33)
  deriving DecidableEq

def encodeResult : Point → Outcome
  | .infinity => .invalidPeer
  | .affine x y => .shared ((#v[UInt8.ofNat (2 + y.val % 2)] : Vector UInt8 1) ++ toBE 32 x.val)

def derive (v : Vector UInt8 33) (d : Nat) : Outcome :=
  match LiftX.peer v with
  | none => .invalidPeer
  | some p =>
    if h : 0 < d ∧ d < Fn.modulus then encodeResult (Point.mul ⟨d,h.2⟩ p)
    else .invalidScalar

def reference (v : Vector UInt8 33) (d : Vector UInt8 32) : Outcome :=
  derive v (ofBE d.toList)

end Crypto.Secp256k1.ECDH
