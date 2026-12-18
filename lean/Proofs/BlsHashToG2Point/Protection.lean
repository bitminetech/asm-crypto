import Proofs.BlsHashToG2Point.Whole
import Proofs.BlsHashToG2Point.Preserve

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3700000

namespace Crypto.BlsHashToG2Point
open EthLib.Cryptography.Bls (Fp2 G1 G2)
open EthLib.Cryptography.Bls.HashToCurve
open Crypto.BlsFp6Mul (fromFp2 toFp2)

open Crypto.Baseline (Address BorrowScope Region)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsXmd.ARM64 (Same)
open Crypto.HMACSHA256 (stackRegion)

structure Protection (l : Layout) (msg : Input l l.msg) (dst : Input l l.dst)
    (sc : BorrowScope) (sp : Address) (d : Nat) : Prop where
  separate : l.work.Disjoint (pointRegion l.point)
  msgAligned : msg.region.base.toNat % 8 = 0
  dstAligned : dst.region.base.toNat % 8 = 0
  msgSize : msg.size < 2^64
  dstSize : dst.size < 2^64
  msgSeparate : msg.region.Disjoint (pointRegion l.point)
  dstSeparate : dst.region.Disjoint (pointRegion l.point)
  msgHeld : ∀ p, msg.region.Contains p → sc.shared p
  dstHeld : ∀ p, dst.region.Contains p → sc.shared p
  writes : ∀ p, sc.exclusive p ↔ l.work.Contains p ∨
    (pointRegion l.point).Contains p ∨ (stackRegion sp d).Contains p
  distinct : ∀ p, sc.shared p → ¬sc.exclusive p

structure Published (l : Layout) (sc : BorrowScope) (sp : Address) (d : Nat)
    (initial current : Arm64.Memory) (code : Address) : Prop where
  answer : Answer l current code
  failure : code ≠ 0#64 → Same initial current (pointRegion l.point)
  frame : ∀ p, sc.protected p → ¬l.work.Contains p → ¬(stackRegion sp d).Contains p →
    ¬(pointRegion l.point).Contains p → current.cells p = initial.cells p

variable {l : Layout} {sc : BorrowScope} {sp code : Address} {d : Nat} {m n o : Arm64.Memory}
  {msg : Input l l.msg} {dst : Input l l.dst}

theorem Protection.publish (p : Protection l msg dst sc sp d) (v : l.Valid)
    (answer : Answer l n code)
    (frame : Footprint l sp d m n (if code = 0#64 then .success else .failure))
    (failure : code ≠ 0#64 → Same m n (pointRegion l.point))
    (same : ∀ q, sc.protected q → n.cells q = o.cells q) :
    Published l sc sp d m o code := by
  have cells : Same n o (pointRegion l.point) :=
    fun q hit => (same q (.inr ((p.writes q).mpr (.inr (.inl hit))))).symm
  refine ⟨answer.preserve v cells,fun bad => (failure bad).trans cells,?_⟩
  exact fun q held work stack out => (same q held).symm.trans (frame.frame q work stack (fun _ => out))

theorem Published.shared (r : Published l sc sp d m o code) (p : Protection l msg dst sc sp d)
    (q : Address) (h : sc.shared q) : o.cells q = m.cells q := by
  have no := mt (p.writes q).mpr (p.distinct q h)
  exact r.frame q (.inl h) (fun a => no (.inl a)) (fun a => no (.inr (.inr a)))
    (fun a => no (.inr (.inl a)))

#print axioms Protection.publish
#print axioms Published.shared

end Crypto.BlsHashToG2Point
