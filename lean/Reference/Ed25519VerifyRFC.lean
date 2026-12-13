import Reference.Ed25519SignRFC
import Proofs.Ed25519PointDecode.Reference

namespace Crypto.Reference.Ed25519VerifyRFC

open Crypto.Ed25519
open EthLib.Base.ByteOrder (ofLE)
open Ed25519SignRFC (binaryMultiple)
open PointEncode (Encoding prime)
open PointMul (Affine)

def affine (x y : PointDouble.F) : Option Affine :=
  letI : Decidable (PointDouble.OnCurve x y) := by
    unfold PointDouble.OnCurve
    infer_instance
  if h : PointDouble.OnCurve x y then some ⟨x, y, h⟩ else none

def decode (encoded : Encoding) : Option Affine :=
  (PointDecode.reference encoded).bind fun (x, y) => affine x y

def encode (point : Affine) : Encoding :=
  PointEncode.encodeAffine point.x.val point.y.val

def base : Affine :=
  PointMul.normalize PublicKey.basePointBytes PublicKey.basePointBytes_formed

def challenge (r a : Encoding) (message : ByteArray) : Nat :=
  ofLE (Ed25519HashRFC.reference ⟨(r ++ a).toArray⟩ message).2 % ScalarAdd.order

def samePoint (p q : Affine) : Bool :=
  decide (p.x.val = q.x.val ∧ p.y.val = q.y.val)

structure Result where
  status : UInt64
  valid : Option Bool
  deriving Repr, DecidableEq

/-- Pure Ed25519 verification using the reduced challenge and the
uncofactored equation of the example in RFC 8032 §6. The ABI distinguishes
invalid public-key encoding from a completed verification. -/
def reference (a : Encoding) (message : ByteArray) (r s : Encoding) : Result :=
  match decode a with
  | none => ⟨5, none⟩
  | some key =>
    let scalar := ofLE s
    if scalar ≥ ScalarAdd.order then ⟨0, some false⟩
    else
      match decode r with
      | none => ⟨0, some false⟩
      | some nonce =>
        let left := binaryMultiple base 256 scalar
        let right := nonce + binaryMultiple key 256 (challenge r a message)
        ⟨0, some (samePoint left right)⟩

end Crypto.Reference.Ed25519VerifyRFC
