import Proofs.BlsCoreVerifyPoint.Wire
import Proofs.BlsCoreVerifyPoint.PairAccess
import Proofs.BlsCoreVerifyPoint.Result

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsCoreVerifyPoint

open Crypto.Baseline (Address BorrowScope)
open Crypto.BlsMillerLoop (Stack)
open Crypto.BlsHashToG2Point (Input)
open Crypto.BlsG1Double (readPoint)
open Crypto.BlsG1Affine (decode)
open EthLib.Base (packBytes)
open EthLib.Cryptography.Bls (G1)
open EthLib.Cryptography.Bls.Signatures (DST coreVerify)

structure Protection (l : Layout) (k : Stack) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (sc : BorrowScope) : Prop where
  msgAligned : msg.region.base.toNat % 8 = 0
  dstAligned : dst.region.base.toNat % 8 = 0
  msgSize : msg.size < 2^64
  dstSize : dst.size < 2^64
  keyHeld : ∀ p, l.key.Contains p → sc.shared p
  signatureHeld : ∀ p, l.sig.Contains p → sc.shared p
  msgHeld : ∀ p, msg.region.Contains p → sc.shared p
  dstHeld : ∀ p, dst.region.Contains p → sc.shared p
  writes : ∀ p, sc.exclusive p ↔ owned l k p
  distinct : ∀ p, sc.shared p → ¬sc.exclusive p

/-- The point interface receives a Jacobian key after validation. For every encoding
that validates to this key, the returned word is exactly EthLib's core verification bit. -/
structure Post (l : Layout) (k : Stack) (sc : BorrowScope) (m n : Arm64.Memory) : Prop where
  value : Result l (readPoint m l.point) (wire l m) n
  ethlib : ∀ pk : Vector UInt8 48, G1.keyValidatePoint pk = .ok (decode (readPoint m l.point)) →
    n.read64 l.valid = if coreVerify (packBytes pk) l.msg (packBytes (wire l m)) DST then 1 else 0
  frame : ∀ p, sc.protected p → ¬owned l k p → n.cells p = m.cells p

variable {l : Layout} {k : Stack} {sc : BorrowScope} {m n o : Arm64.Memory}
  {msg : Input l.hash l.msg} {dst : Input l.hash DST}

theorem Protection.publish (p : Protection l k msg dst sc) (v : l.Valid)
    (value : Result l (readPoint m l.point) (wire l m) n) (h : Effect l k m n)
    (same : ∀ q, sc.protected q → n.cells q = o.cells q) : Post l k sc m o := by
  have res := value.keep v (n := o) (fun q hit => (same q (.inr ((p.writes q).mpr (.inr (.inl hit))))).symm)
  refine ⟨res,?_,?_⟩
  · intro pk ok
    rw [core pk ok]
    exact res
  · intro q held away
    exact (same q held).symm.trans (h.frame q (fun z => away (.inl z))
      (fun z => away (.inr (.inl z))) (fun z => away (.inr (.inr z))))

theorem Post.shared (r : Post l k sc m o) (p : Protection l k msg dst sc) (q : Address)
    (h : sc.shared q) : o.cells q = m.cells q :=
  r.frame q (.inl h) (mt (p.writes q).mpr (p.distinct q h))

#print axioms Protection.publish
#print axioms Post.shared

end Crypto.BlsCoreVerifyPoint
