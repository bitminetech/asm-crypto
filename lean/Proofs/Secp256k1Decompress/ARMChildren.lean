import Proofs.Secp256k1Decompress.ARMFull

import Proofs.Secp256k1PointAffine.ARMWrapperTrace

namespace Crypto.Secp256k1.Decompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (frame_base_end regionSlices_disjoint)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)


attribute [local irreducible] LiftX.lift inputBytes liftedEntry affineEntry

theorem SamePublic.projective_eq {s t : State} (h : SamePublic s t) :
    (projective s).base = (projective t).base := by
  unfold projective stackBuffer
  rw [h.stack]

theorem SamePublic.coord_eq {s t : State} (h : SamePublic s t) :
    (coordinatesArea s).base = (coordinatesArea t).base := by
  unfold coordinatesArea stackBuffer
  rw [h.stack]

theorem lift_run_public {base : BitVec 64} {s t : State}
    (left : Invocation base s) (right : Invocation base t) (same : SamePublic s t)
    {p q} (first : LiftRun base s p) (second : LiftRun base t q) : p = q := by
  obtain ⟨u,tr,path,obs,r,rfl⟩ := first
  obtain ⟨v,ts,run,obs',r',rfl⟩ := second
  have x := left.lift_ready.1
  have y := right.lift_ready.1
  have entry : LiftX.ARM64.SamePublic (liftedEntry s) (liftedEntry t) := by
    refine ⟨?_,?_,?_,left.input_eq.trans (same.bytes.trans right.input_eq.symm),x.link.trans y.link.symm⟩
    · rw [x.stack,y.stack,same.local_eq]
    · rw [x.lift_geometry.2.1,y.lift_geometry.2.1,same.input]
    · rw [x.lift_geometry.2.2,y.lift_geometry.2.2,same.projective_eq]
  have h := LiftX.ARM64.Observed.public_trace left.lift_invocation right.lift_invocation entry obs obs'
  have last := LiftX.ARM64.leave_public left.lift_invocation right.lift_invocation entry path run r r'
  rw [h,last]

theorem affine_same {base : BitVec 64} {s t u v : State} (same : SamePublic s t)
    (x : Ready true base s u) (y : Ready true base t v) : PointAffine.ARM64.SameEntry u v := by
  refine ⟨x.pc.trans y.pc.symm,?_,?_,?_,x.link.trans y.link.symm⟩
  · rw [x.stack,y.stack,same.local_eq]
  · rw [x.first,y.first,same.projective_eq]; rfl
  · rw [x.result,y.result,same.coord_eq]; rfl

theorem AfterLift.status_eq {base : BitVec 64} {s t u v : State} (same : SamePublic s t)
    (x : AfterLift base s u) (y : AfterLift base t v) :
    u.readReg64 .x0 = v.readReg64 .x0 := by
  have a := x.value
  have b := y.value
  unfold liftValue at a b
  rw [same.bytes] at a
  cases h : LiftX.lift (inputBytes t) <;> simp only [h,decodedValue] at a b
  · exact a.trans b.symm
  · exact a.1.trans b.1.symm

end Crypto.Secp256k1.Decompress.ARM64
