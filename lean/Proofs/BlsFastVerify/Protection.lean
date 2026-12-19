import Proofs.BlsFastVerify.Answer

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsFastVerify

open Crypto.Baseline (Address BorrowScope)
open Crypto.BlsMillerLoop (Stack)
open Crypto.BlsHashToG2Point (Input)
open Crypto.BlsCoreVerify (wire)
open EthLib.Cryptography.Bls.Signatures (DST fastAggregateVerify)

def owned (l : Layout) (k : Stack) (p : Address) :=
  l.work.Contains p ∨ l.out.Contains p ∨ k.full.Contains p

structure Protection (l : Layout) (k : Stack) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (sc : BorrowScope) : Prop where
  msgAligned : msg.region.base.toNat % 8 = 0
  dstAligned : dst.region.base.toNat % 8 = 0
  msgSize : msg.size < 2^64
  dstSize : dst.size < 2^64
  keyHeld : ∀ p, l.keys.region.Contains p → sc.shared p
  signatureHeld : ∀ p, l.sig.Contains p → sc.shared p
  msgHeld : ∀ p, msg.region.Contains p → sc.shared p
  dstHeld : ∀ p, dst.region.Contains p → sc.shared p
  writes : ∀ p, sc.exclusive p ↔ owned l k p
  distinct : ∀ p, sc.shared p → ¬sc.exclusive p

/-- The outer verdict covers empty lists, invalid keys, cancellation and signature verification. -/
structure Post (l : Layout) (k : Stack) (sc : BorrowScope) (m n : Arm64.Memory) : Prop where
  value : Answer l k m n
  ethlib : n.read64 l.valid =
    if fastAggregateVerify (l.keys.keys m).toArray l.msg (wire (l.core k) m) then 1 else 0
  frame : ∀ p, sc.protected p → ¬owned l k p → n.cells p = m.cells p

variable {l : Layout} {k : Stack} {sc : BorrowScope} {m n o : Arm64.Memory}
  {msg : Input l.hash l.msg} {dst : Input l.hash DST}

theorem Answer.keep (h : Answer l k m n) (v : l.Valid) (frame : BlsMillerLoop.Unchanged n o l.out) :
    Answer l k m o := (BlsPairingCheck.keep_word frame v.out).trans h

theorem Protection.publish (p : Protection l k msg dst sc) (v : l.Valid)
    (value : Answer l k m n) (h : Effect l k m n)
    (same : ∀ q, sc.protected q → n.cells q = o.cells q) : Post l k sc m o := by
  have res := value.keep v (o := o) (fun q hit => (same q (.inr ((p.writes q).mpr (.inr (.inl hit))))).symm)
  refine ⟨res,res,?_⟩
  · intro q held away
    exact (same q held).symm.trans (h.frame q (fun z => away (.inl z))
      (fun z => away (.inr (.inl z))) (fun z => away (.inr (.inr z))))

theorem Post.shared (r : Post l k sc m o) (p : Protection l k msg dst sc) (q : Address)
    (h : sc.shared q) : o.cells q = m.cells q :=
  r.frame q (.inl h) (mt (p.writes q).mpr (p.distinct q h))

#print axioms Answer.keep
#print axioms Protection.publish
#print axioms Post.shared

end Crypto.BlsFastVerify
