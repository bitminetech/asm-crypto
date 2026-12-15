import Proofs.Secp256k1Decompress.RISCVFull

import Proofs.Secp256k1PointAffine.RISCVWrapperTrace

namespace Crypto.Secp256k1.Decompress.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256 (frame_base_end regionSlices_disjoint)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.Secp256k1.ModPow.RISCV64 (Readable Writable)


attribute [local irreducible] LiftX.lift inputBytes liftedEntry affineEntry

theorem SamePublic.projective_eq {s t : CPU} (h : SamePublic s t) :
    (projective s).base = (projective t).base := by
  unfold projective stackBuffer
  rw [h.stack]

theorem SamePublic.coord_eq {s t : CPU} (h : SamePublic s t) :
    (coordinatesArea s).base = (coordinatesArea t).base := by
  unfold coordinatesArea stackBuffer
  rw [h.stack]

theorem lift_run_public {base : BitVec 64} {s t : CPU}
    (left : Invocation base s) (right : Invocation base t) (same : SamePublic s t)
    {p q} (first : LiftRun base s p) (second : LiftRun base t q) : p = q := by
  obtain ⟨u,tr,path,obs,r,rfl⟩ := first
  obtain ⟨v,ts,run,obs',r',rfl⟩ := second
  have x := left.lift_ready.1
  have y := right.lift_ready.1
  have entry : LiftX.RISCV64.SamePublic (liftedEntry s) (liftedEntry t) := by
    refine ⟨?_,?_,?_,left.input_eq.trans (same.bytes.trans right.input_eq.symm),x.link.trans y.link.symm⟩
    · rw [x.stack,y.stack,same.local_eq]
    · rw [x.lift_geometry.2.1,y.lift_geometry.2.1,same.input]
    · rw [x.lift_geometry.2.2,y.lift_geometry.2.2,same.projective_eq]
  have h := LiftX.RISCV64.Observed.public_trace left.lift_invocation right.lift_invocation entry obs obs'
  have last := LiftX.RISCV64.leave_public left.lift_invocation right.lift_invocation entry path run r r'
  rw [h,last]

theorem affine_same {base : BitVec 64} {s t u v : CPU} (same : SamePublic s t)
    (x : Ready true base s u) (y : Ready true base t v) : PointAffine.RISCV64.SameEntry u v := by
  refine ⟨x.pc.trans y.pc.symm,?_,?_,?_,x.link.trans y.link.symm⟩
  · rw [x.stack,y.stack,same.local_eq]
  · rw [x.result,y.result,same.coord_eq]; rfl
  · rw [x.first,y.first,same.projective_eq]; rfl

theorem AfterLift.status_eq {base : BitVec 64} {s t u v : CPU} (same : SamePublic s t)
    (x : AfterLift base s u) (y : AfterLift base t v) :
    u.reg 10 = v.reg 10 := by
  have a := x.value
  have b := y.value
  unfold liftValue at a b
  rw [same.bytes] at a
  cases h : LiftX.lift (inputBytes t) <;> simp only [h,decodedValue] at a b
  · exact a.trans b.symm
  · exact a.1.trans b.1.symm

end Crypto.Secp256k1.Decompress.RISCV64
