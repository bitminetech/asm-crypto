import Proofs.KzgVerifyImpl.Canonical

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl

open Crypto.BlsMillerLoop (Stack Within)
open Crypto.BlsCoreVerifyPoint (Child)
open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsG1Double (pointValue readPoint coordinates decode onCurve)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.HMACSHA256 (stackRegion)
open EthLib.Cryptography.Bls (G1 G2)

variable {l : Layout} {k : Stack} {m n : Arm64.Memory} {arg : Input} {depth : Nat}

def Slot.head (b : Slot) (l : Layout) (w : Nat) : Region := ⟨l.ptr b,w⟩

theorem Layout.Valid.splitHeads (v : l.Valid) (a b : Slot) (d e : Nat)
    (h : a ≠ b) (left : d ≤ a.width) (right : e ≤ b.width) :
    (a.head l d).Disjoint (b.head l e) :=
  fun p hit => v.distinct h p ⟨(v.headSlot a d left).2 p hit.1,(v.headSlot b e right).2 p hit.2⟩

theorem Space.away (v : Space l k) (fit : depth ≤ k.depth) (a : Slot) (d : Nat)
    (len : d ≤ a.width) : (stackRegion k.child depth).Disjoint (a.head l d) :=
  fun p hit => v.saved a p ⟨Stack.child_in v.room fit p hit.1,(v.layout.headSlot a d len).2 p hit.2⟩

theorem Space.linkAway (v : Space l k) (a : Slot) (d : Nat) (len : d ≤ a.width) :
    (a.head l d).Disjoint k.returnSlot :=
  fun p hit => v.saved a p ⟨Stack.link_in v.room p hit.2,(v.layout.headSlot a d len).2 p hit.1⟩

theorem AfterGenP.valid (d : AfterGenP l m arg) :
    BlsG1Neg.Valid (readPoint m l.p) ∧ onCurve (decode (readPoint m l.p)) := by
  have e : decode (readPoint m l.p) = G1.generator := d.generator.decode
  rw [e]
  exact ⟨d.generator.canonical,.inr BlsSkToPk.generator_curve⟩

theorem AfterGenP.complete (d : AfterGenP l m arg) (v : Space l k)
    (c : Child k depth ⟨l.work,144⟩ m n)
    (out : pointValue n l.work = coordinates (BlsG1Mul.reference (readLimbs m l.scalar).value
      (decode (readPoint m l.p)))) : Trail l k m n ∧ Data l n arg .mulP := by
  have u := Update.child v c (v.layout.headSlot .work 144 (by decide)).2
  exact ⟨u.toTrail,d.advance v u (d.product out)⟩

theorem AfterMulP.complete (d : AfterMulP l m arg) (v : Space l k)
    (c : Child k depth ⟨l.p,144⟩ m n)
    (out : pointValue n l.p = BlsG1Add.reference (readPoint m l.area) (readPoint m l.work)) :
    Trail l k m n ∧ Data l n arg .addP := by
  have u := Update.child v c (v.layout.headSlot .p 144 (by decide)).2
  exact ⟨u.toTrail,d.advance v u (d.source.commitment.add d.product out)⟩

theorem AfterGenQ.complete (d : AfterGenQ l m arg) (v : Space l k)
    (c : Child k depth ⟨l.work,288⟩ m n)
    (out : BlsG2Double.pointValue n l.work = BlsG2Double.coordinates
      (BlsG2Mul.reference (readLimbs m l.scalar).value
        (BlsG2Double.decode (BlsG2Double.readPoint m l.q)))) : Trail l k m n ∧ Data l n arg .mulQ := by
  have u := Update.child v c (v.layout.headSlot .work 288 (by decide)).2
  exact ⟨u.toTrail,d.advance v u (d.product out)⟩

theorem AfterMulQ.complete (d : AfterMulQ l m arg) (v : Space l k)
    (c : Child k depth ⟨l.q,288⟩ m n)
    (out : BlsG2Double.pointValue n l.q =
      BlsG2Add.reference (BlsG2Double.readPoint m l.setup) (BlsG2Double.readPoint m l.work)) :
    Trail l k m n ∧ Data l n arg .addQ := by
  have u := Update.child v c (v.layout.headSlot .q 288 (by decide)).2
  exact ⟨u.toTrail,d.advance v u (d.finish out)⟩

#print axioms Layout.Valid.splitHeads
#print axioms Space.away
#print axioms Space.linkAway
#print axioms AfterGenP.valid
#print axioms AfterGenP.complete
#print axioms AfterMulP.complete
#print axioms AfterGenQ.complete
#print axioms AfterMulQ.complete

end Crypto.Kzg.VerifyImpl
