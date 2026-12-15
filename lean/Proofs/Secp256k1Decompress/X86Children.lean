import Proofs.Secp256k1Decompress.X86Full

import Proofs.Secp256k1PointAffine.X86WrapperTrace

namespace Crypto.Secp256k1.Decompress.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (frame_base_end regionSlices_disjoint)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.Secp256k1.ModPow.X86_64 (Readable Writable)


attribute [local irreducible] LiftX.lift inputBytes liftedEntry affineEntry

theorem SamePublic.projective_eq {s t : Cpu} (h : SamePublic s t) :
    (projective s).base = (projective t).base := by
  unfold projective stackBuffer
  rw [h.stack]

theorem SamePublic.coord_eq {s t : Cpu} (h : SamePublic s t) :
    (coordinatesArea s).base = (coordinatesArea t).base := by
  unfold coordinatesArea stackBuffer
  rw [h.stack]

theorem lift_run_public {base : BitVec 64} {a b : Authority} {s t : Cpu}
    (left : Invocation base a s) (right : Invocation base b t) (same : SamePublic s t)
    {p q} (first : LiftRun base a s p) (second : LiftRun base b t q) : p = q := by
  obtain ⟨u,tr,path,obs,r,rfl⟩ := first
  obtain ⟨v,ts,run,obs',r',rfl⟩ := second
  have x := left.lift_ready.1
  have y := right.lift_ready.1
  have entry : LiftX.X86_64.SamePublic (liftedEntry s) (liftedEntry t) := by
    refine ⟨?_,?_,?_,left.input_eq.trans (same.bytes.trans right.input_eq.symm),x.link.trans y.link.symm⟩
    · rw [x.stack,y.stack,same.local_eq]
    · rw [x.lift_geometry.2.1,y.lift_geometry.2.1,same.input]
    · rw [x.lift_geometry.2.2.1,y.lift_geometry.2.2.1,same.projective_eq]
  have h := LiftX.X86_64.Observed.public_trace left.lift_invocation right.lift_invocation entry obs obs'
  have last := LiftX.X86_64.leave_public left.lift_invocation right.lift_invocation entry path run r r'
  rw [h,last]

theorem affine_same {base : BitVec 64} {s t u v : Cpu} (same : SamePublic s t)
    (x : Ready true base s u) (y : Ready true base t v) : PointAffine.X86_64.SameEntry u v := by
  refine ⟨x.pc.trans y.pc.symm,?_,?_,?_,x.link.trans y.link.symm⟩
  · rw [x.stack,y.stack,same.local_eq]
  · rw [x.first,y.first,same.projective_eq]; rfl
  · rw [x.result,y.result,same.coord_eq]; rfl

theorem AfterLift.status_eq {base : BitVec 64} {s t u v : Cpu} (same : SamePublic s t)
    (x : AfterLift base s u) (y : AfterLift base t v) :
    u.regs.get .rax = v.regs.get .rax := by
  have a := x.value
  have b := y.value
  unfold liftValue at a b
  rw [same.bytes] at a
  cases h : LiftX.lift (inputBytes t) <;> simp only [h,decodedValue] at a b
  · exact a.trans b.symm
  · exact a.1.trans b.1.symm

end Crypto.Secp256k1.Decompress.X86_64
