import Proofs.BlsPsi.ARMCoordinateStage

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsPsi2 (readCoordinate)
open Crypto.BlsPsi2.ARM64 (PlatformFrame)

def affineTarget (y : Bool) (p : BlsG2Neg.Point) : BlsPsi2.Coordinate :=
  if y then (BlsG2Affine.reference p).2 else (BlsG2Affine.reference p).1

def candidateTarget (y : Bool) (p : BlsG2Neg.Point) : BlsPsi2.Coordinate :=
  BlsFp6Mul.product (constantValue y) (conjugate (affineTarget y p))

structure ThroughCoordinates {base : Address} (c : Invocation base) (s : State) : Prop where
  pc : s.pc = base+264#64
  stack : s.sp = c.cpu.sp-384#64
  live : s.status = .Running
  input : s.readReg64 .x20 = c.cpu.readReg64 .x0
  output : s.readReg64 .x19 = c.cpu.readReg64 .x1
  mask : s.readReg64 .x22 = BlsPsi2.finiteMask (!(BlsPsi2.atInfinity (originalPoint c.cpu)))
  platform : PlatformFrame c.cpu s
  x : readCoordinate s.mem s.sp = candidateTarget false (originalPoint c.cpu)
  y : readCoordinate s.mem (s.sp+96#64) = candidateTarget true (originalPoint c.cpu)
  outside : ∀ p, ¬(frame c.cpu).Contains p → s.mem.cells p = c.cpu.mem.cells p
  savedFrame : ∀ p, (saved c.cpu).Contains p → s.mem.cells p = (captured c.cpu).mem.cells p

private theorem affine_setup_value {base : Address} {c : Invocation base} {s : State}
    (ready : ThroughAffine c s) (y : Bool) :
    let t := multiplierReady s
    readCoordinate t.mem (t.sp+coordinateOffset y) = affineTarget y (originalPoint c.cpu) := by
  have prepared := multiplier_arguments ready
  have equal := prepared.2.trans ready.xy
  have stack : (scratch c.cpu).base = (multiplierReady s).sp := by
    rw [scratch_shape,prepared.1.stack]; rfl
  have shape : (readCoordinate (multiplierReady s).mem (scratch c.cpu).base,
      readCoordinate (multiplierReady s).mem ((scratch c.cpu).base+96#64)) =
      BlsG2Affine.reference (originalPoint c.cpu) := equal
  rw [stack] at shape
  cases y
  · simpa only [coordinateOffset, Bool.false_eq_true, if_false, BitVec.add_zero, affineTarget] using congrArg Prod.fst shape
  · exact congrArg Prod.snd shape

private theorem coordinates_done {base : Address} {c : Invocation base} {s m t : State}
    (initialX : readCoordinate s.mem (s.sp+coordinateOffset false) = affineTarget false (originalPoint c.cpu))
    (initialY : readCoordinate s.mem (s.sp+coordinateOffset true) = affineTarget true (originalPoint c.cpu))
    (first : CoordinateDone c false s m) (second : CoordinateDone c true m t) :
    ThroughCoordinates c t := by
  have x := second.other.trans first.value
  rw [initialX] at x
  have y := second.value
  have ySource : readCoordinate m.mem (m.sp+coordinateOffset true) =
      readCoordinate s.mem (s.sp+coordinateOffset true) := first.other
  rw [ySource,initialY] at y
  exact ⟨second.pc,second.stack,second.live,second.input,second.output,second.mask,second.platform,
    by simpa only [Bool.not_true,coordinateOffset,Bool.false_eq_true,if_false,BitVec.add_zero] using x,y,second.outside,second.savedFrame⟩

def coordinatesBound := affineBound+1+2*1227

set_option maxRecDepth 17000 in
set_option maxHeartbeats 8000000 in
theorem through_coordinates {base : Address} (c d : Invocation base) (same : SamePublic c.cpu d.cpu) :
    ∃ left right events, events.length ≤ coordinatesBound ∧
      LinkedExecution (imageAt base) c.cpu events left ∧ ThroughCoordinates c left ∧
      LinkedExecution (imageAt base) d.cpu events right ∧ ThroughCoordinates d right := by
  obtain ⟨l,r,affineTrace,limit,lPath,lAffine,rPath,rAffine⟩ := through_affine c d same
  have lSetup := multiplier_trace lAffine.pc lAffine.live (lPath.keeps_code (c.loaded .wrapper))
  have rSetup := multiplier_trace rAffine.pc rAffine.live (rPath.keeps_code (d.loaded .wrapper))
  have sp : l.sp = r.sp := by rw [lAffine.stack,rAffine.stack,same.sp]
  rw [← sp] at rSetup
  have beginL := lPath.append lSetup
  have beginR := rPath.append rSetup
  have firstL := (multiplier_arguments lAffine).1
  have firstR := (multiplier_arguments rAffine).1
  have lX := affine_setup_value lAffine false
  have rX := affine_setup_value rAffine false
  have lY := affine_setup_value lAffine true
  have rY := affine_setup_value rAffine true
  have lValid : BlsFp6Mul.reduced (readCoordinate (multiplierReady l).mem ((multiplierReady l).sp+coordinateOffset false)) := by
    rw [lX]; exact affine_reduced _ false
  have rValid : BlsFp6Mul.reduced (readCoordinate (multiplierReady r).mem ((multiplierReady r).sp+coordinateOffset false)) := by
    rw [rX]; exact affine_reduced _ false
  obtain ⟨lm,rm,xTrace,xBound,runXL,runXR,afterXL,afterXR⟩ :=
    coordinate_paired beginL beginR same firstL firstR lValid rValid
  have lastLeft := beginL.append runXL
  have lastRight := beginR.append runXR
  have lYValid : BlsFp6Mul.reduced (readCoordinate lm.mem (lm.sp+coordinateOffset true)) := by
    have preserved : readCoordinate lm.mem (lm.sp+coordinateOffset true) =
      readCoordinate (multiplierReady l).mem ((multiplierReady l).sp+coordinateOffset true) := afterXL.other
    rw [preserved,lY]; exact affine_reduced _ true
  have rYValid : BlsFp6Mul.reduced (readCoordinate rm.mem (rm.sp+coordinateOffset true)) := by
    have preserved : readCoordinate rm.mem (rm.sp+coordinateOffset true) =
      readCoordinate (multiplierReady r).mem ((multiplierReady r).sp+coordinateOffset true) := afterXR.other
    rw [preserved,rY]; exact affine_reduced _ true
  obtain ⟨left,right,yTrace,yBound,runYL,runYR,afterYL,afterYR⟩ :=
    coordinate_paired lastLeft lastRight same (next_coordinate afterXL) (next_coordinate afterXR) lYValid rYValid
  refine ⟨left,right,_,?_,lastLeft.append runYL,coordinates_done lX lY afterXL afterYL,
    lastRight.append runYR,coordinates_done rX rY afterXR afterYR⟩
  simp only [List.length_append,List.length_singleton,coordinatesBound]
  omega

end Crypto.BlsPsi.ARM64
