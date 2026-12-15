import Reference.P256PublicKey
import Reference.P256PointLoad
import EthLib.Cryptography.Secp256r1.Encoding

namespace Crypto.P256.ECDH

open EthLib.Cryptography.Secp256r1 (Fp Fn Point)
open EthLib.Base.ByteOrder (ofBE toBE)

inductive Outcome where
  | invalidPeer
  | invalidScalar
  | shared (bytes : Vector UInt8 32)
  deriving DecidableEq

def peer (p : Vector UInt8 65) :=
  Point.decodeUncompressed (ByteArray.mk p.toArray)

def encodeResult : Point → Outcome
  | .infinity => .invalidPeer
  | .affine x _ => .shared (toBE 32 x.val)

def derive (p : Vector UInt8 65) (d : Nat) : Outcome :=
  match peer p with
  | none => .invalidPeer
  | some q =>
    if h : 0 < d ∧ d < Fn.modulus then
      encodeResult (Point.mul ⟨d,h.2⟩ q)
    else .invalidScalar

def reference (p : Vector UInt8 65) (d : Vector UInt8 32) :=
  derive p (ofBE d.toList)

end Crypto.P256.ECDH
