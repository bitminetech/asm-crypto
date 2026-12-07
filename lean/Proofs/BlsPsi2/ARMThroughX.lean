import Proofs.BlsPsi2.ARMPlatform
import Proofs.BlsPsi2.ARMSelectionRun
import Proofs.BlsG2Double.Representation

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp6Neg (fp2_bytes_agree)
open Crypto.BlsFp6MulV (representative)

def pointAddr (s : State) := (pointArea s).base

def expectedX (p : BlsG2Neg.Point) :=
  if atInfinity p then representative p.x else scale (BlsG2Affine.reference p).1

def expectedY (p : BlsG2Neg.Point) :=
  if atInfinity p then representative p.y else negate (BlsG2Affine.reference p).2

theorem initial_coordinate (s : State) (upper : Bool) :
    readCoordinate s.mem (coordinateArea (pointAddr s) (if upper then 1 else 0)).base =
      representative (if upper then (originalPoint s).y else (originalPoint s).x) := by
  cases upper <;> exact (Crypto.BlsG2Double.bytes_value _).symm

structure ThroughX {base : Address} (c : Invocation base) (out : State) : Prop where
  pc : out.pc = base+208#64
  point : out.readReg64 .x19 = c.cpu.readReg64 .x0
  platform : PlatformFrame c.cpu out
  mask : out.readReg64 .x20 = finiteMask (!(atInfinity (originalPoint c.cpu)))
  stack : out.sp = c.cpu.sp-288#64
  live : out.status = .Running
  x : readCoordinate out.mem (coordinateArea (pointAddr c.cpu) 0).base = expectedX (originalPoint c.cpu)
  y : readCoordinate out.mem ((scratch c.cpu).base+96#64) = (BlsG2Affine.reference (originalPoint c.cpu)).2
  oldY : readCoordinate out.mem (coordinateArea (pointAddr c.cpu) 1).base = representative (originalPoint c.cpu).y
  frame : ∀ p, ¬(frame c.cpu).Contains p → ¬(pointArea c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p
  savedFrame : ∀ p, (saved c.cpu).Contains p → out.mem.cells p = (headState c.cpu).mem.cells p

theorem scaled_original {base : Address} (c : Invocation base) {s : State}
    (a : ThroughScale c s) (sec : Bool) :
    readCoordinate s.mem (coordinateArea (pointAddr c.cpu) (selectIndex sec)).base =
      readCoordinate c.cpu.mem (coordinateArea (pointAddr c.cpu) (selectIndex sec)).base := by
  apply congrArg BlsFp2Add.Coefficients.values
  apply fp2_bytes_agree _ _ (coordinate_valid c.pointValid (selectIndex sec))
  intro q hit
  apply a.frame
  · exact fun stack => c.stackPoint q ⟨stack,coordinate_inside c.pointValid _ q hit⟩
  · exact fun z => temporary_disjoint c.pointValid (i := selectIndex sec)
      (by cases sec <;> decide) q ⟨z,hit⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem after_select_x {base : Address} {s out : State} (c : Invocation base)
    (a : ThroughScale c s) (b : SelectionResult base false (!(atInfinity (originalPoint c.cpu))) s out) :
    ThroughX c out := by
  refine ⟨b.pc,b.point.trans a.point,a.platform.trans b.platform,b.mask.trans a.mask,b.stack.trans a.stack,b.live,?_,?_,?_,?_,?_⟩
  · have x := b.value
    rw [a.point] at x
    change readCoordinate out.mem (coordinateArea (pointAddr c.cpu) 0).base =
      (if !(atInfinity (originalPoint c.cpu)) then
        readCoordinate s.mem (temporary (pointAddr c.cpu)).base else
        readCoordinate s.mem (coordinateArea (pointAddr c.cpu) 0).base) at x
    have scaled : readCoordinate s.mem (temporary (pointAddr c.cpu)).base = _ := a.x
    have original : readCoordinate s.mem (coordinateArea (pointAddr c.cpu) 0).base = representative (originalPoint c.cpu).x :=
      (scaled_original c a false).trans (initial_coordinate c.cpu false)
    rw [x,scaled,original]
    cases e : atInfinity (originalPoint c.cpu) <;> simp only [expectedX,e,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false]
  · let y := (scratch c.cpu).base+96#64
    have fit : (BlsFp6Neg.fp2Region y).Valid :=
      Crypto.HMACSHA256.regionSlice_valid _ 96 96 (scratch_valid c) (by change 96+96 ≤ 192; decide)
    have agree := fp2_bytes_agree out.mem s.mem fit (fun p h => b.outside p (fun collision => by
      rw [a.point] at collision
      exact c.stackPoint p ⟨scratch_inside c (Crypto.HMACSHA256.regionSlice_inside _ 96 96
        (scratch_valid c) (by change 96+96 ≤ 192; decide) p h),coordinate_inside c.pointValid 0 p collision⟩))
    exact (congrArg BlsFp2Add.Coefficients.values agree).trans a.y
  · have agree := fp2_bytes_agree out.mem s.mem (coordinate_valid c.pointValid 1) (fun p h =>
      b.outside p (fun collision => by
        rw [a.point] at collision
        exact coordinate_disjoint c.pointValid (by decide : (0 : Fin 3) ≠ 1) p ⟨collision,h⟩))
    exact (congrArg BlsFp2Add.Coefficients.values agree).trans
      ((scaled_original c a true).trans (initial_coordinate c.cpu true))
  · intro p noFrame noPoint
    have old := a.frame p noFrame (fun h => noPoint (coordinate_inside c.pointValid 2 p h))
    exact (b.outside p (fun hit => by rw [a.point] at hit; exact noPoint (coordinate_inside c.pointValid 0 p hit))).trans old
  · intro p held
    exact (b.outside p (fun hit => by
      rw [a.point] at hit
      exact c.stackPoint p ⟨saved_inside c held,coordinate_inside c.pointValid 0 p hit⟩)).trans (a.savedFrame p held)

def xBound : Nat := scaleBound + 69

theorem through_x {base : Address} (c d : Invocation base) (same : SamePublic c.cpu d.cpu) :
    ∃ left right events, events.length ≤ xBound ∧
      LinkedExecution (imageAt base) c.cpu events left ∧ ThroughX c left ∧
      LinkedExecution (imageAt base) d.cpu events right ∧ ThroughX d right := by
  obtain ⟨s,t,before,elapsed,aL,oL,aR,oR⟩ := through_scale c d same
  have L := run_selection c aL false _ oL.pc oL.live oL.point oL.mask
  have R := run_selection d aR false _ oR.pc oR.live oR.point oR.mask
  have pubSP : s.sp = t.sp := by rw [oL.stack,oR.stack,same.sp]
  have pubPoint : s.readReg64 .x19 = t.readReg64 .x19 := by rw [oL.point,oR.point,same.point]
  have agreed := R.1
  rw [← pubSP,← pubPoint] at agreed
  have len : (selectionEvents base s.sp (s.readReg64 .x19) false).length = 69 := rfl
  have bound : (before ++ selectionEvents base s.sp (s.readReg64 .x19) false).length ≤ xBound := by
    rw [List.length_append,len,xBound]
    omega
  exact ⟨selectionState false s,selectionState false t,_,bound,aL.append L.1,after_select_x c oL L.2,
    aR.append agreed,after_select_x d oR R.2⟩

end Crypto.BlsPsi2.ARM64
