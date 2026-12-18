import Proofs.BlsHashToG2.Publish
import Proofs.BlsHashToG2.Zero

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 850000

namespace Crypto.BlsHashToG2

open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.BlsG2Double (readPoint pointRegion)
open Crypto.BlsXmd.ARM64 (Same)

open EthLib.Cryptography.Bls (G1 G2 BlsError)

variable {l : Layout} {top code : Address} {depth : Nat} {m n : Arm64.Memory} {q : G2}

theorem Space.narrow (h : Space l top depth) {k : Nat} (b : k ≤ depth) : Space l top k :=
  ⟨h.valid,Nat.le_trans b h.available,fun p v => h.scratch p ⟨h.sub b v.1,v.2⟩,
    fun p v => h.output p ⟨h.sub b v.1,v.2⟩⟩

theorem worker_error {err : BlsError} (h : BlsHashToG2Point.Answer l.child m code)
    (value : BlsHashToG2Point.reference l.msg l.dst = .error err) : code = 10#64 := by
  have status : code = BlsHashToG2Point.status l.msg l.dst := h.1
  rw [status,BlsHashToG2Point.status,value]
  rfl

structure Computed (l : Layout) (m : Arm64.Memory) (q : G2) : Prop where
  value : BlsHashToG2Point.reference l.msg l.dst = .ok q
  point : G1.projectiveEq (BlsG2Double.decode (readPoint m l.temp)) q = true
  canonical : BlsG2Mul.Canonical m l.temp

theorem worker_ok (h : BlsHashToG2Point.Answer l.child m code)
    (value : BlsHashToG2Point.reference l.msg l.dst = .ok q) : code = 0#64 ∧ Computed l m q := by
  have status : code = BlsHashToG2Point.status l.msg l.dst := h.1
  rw [BlsHashToG2Point.status,value] at status
  have ok : code = 0#64 := status
  obtain ⟨⟨u,v,point⟩,valid⟩ := h.2 ok
  change BlsHashToG2Point.reference l.msg l.dst = .ok u at v
  have same : u = q := Except.ok.inj (v.symm.trans value)
  subst u
  exact ⟨ok,value,point,valid⟩

theorem Computed.zero (h : Computed l m q) : zWord m l.temp = 0#64 ↔ q.isInfinity = true :=
  zWord_zero h.canonical h.point

theorem Computed.infinity (h : Computed l n q) (room : Space l top depth) (fits : l.fits)
    (frame : Hashed l top depth m n) (inf : q.isInfinity = true) :
    Answer l top depth m n 12#64 := by
  have success : BlsHashToG2Point.Answer l.child n 0#64 := by
    refine ⟨?_,fun _ => ⟨⟨q,h.value,h.point⟩,h.canonical⟩⟩
    change 0#64 = BlsHashToG2Point.status l.msg l.dst
    rw [BlsHashToG2Point.status,h.value]
    rfl
  exact Answer.infinity room fits frame success ((affine _ _ h.point).1.trans inf)

#print axioms Space.narrow
#print axioms worker_error
#print axioms worker_ok
#print axioms Computed.zero
#print axioms Computed.infinity

end Crypto.BlsHashToG2
