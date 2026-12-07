import Proofs.BlsPsi2.ARMThroughNeg
import Proofs.BlsPsi2.ARMNormalizedState

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp6MulV (representative)
open Crypto.BlsFp6Neg (fp2_bytes_agree)

structure ThroughY {base : Address} (c : Invocation base) (out : State) : Prop where
  pc : out.pc = base+276#64
  point : out.readReg64 .x19 = c.cpu.readReg64 .x0
  platform : PlatformFrame c.cpu out
  mask : out.readReg64 .x20 = finiteMask (!(atInfinity (originalPoint c.cpu)))
  stack : out.sp = c.cpu.sp-288#64
  live : out.status = .Running
  x : readCoordinate out.mem (coordinateArea (pointAddr c.cpu) 0).base = expectedX (originalPoint c.cpu)
  y : readCoordinate out.mem (coordinateArea (pointAddr c.cpu) 1).base = expectedY (originalPoint c.cpu)
  frame : ∀ p, ¬(frame c.cpu).Contains p → ¬(pointArea c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p
  savedFrame : ∀ p, (saved c.cpu).Contains p → out.mem.cells p = (headState c.cpu).mem.cells p

theorem after_select_y {base : Address} {s out : State} (c : Invocation base)
    (a : ThroughNeg c s) (b : SelectionResult base true (!(atInfinity (originalPoint c.cpu))) s out) :
    ThroughY c out := by
  have side (p : Address) (outside : ¬(coordinateArea (pointAddr c.cpu) 1).Contains p) :
      out.mem.cells p = s.mem.cells p := b.outside p (fun inY => by rw [a.point] at inY; exact outside inY)
  refine ⟨b.pc,b.point.trans a.point,a.platform.trans b.platform,b.mask.trans a.mask,b.stack.trans a.stack,b.live,?_,?_,?_,?_⟩
  · have agree := fp2_bytes_agree out.mem s.mem (coordinate_valid c.pointValid 0) (fun p h =>
      side p (fun collision => coordinate_disjoint c.pointValid (by decide : (1 : Fin 3) ≠ 0) p ⟨collision,h⟩))
    exact (congrArg BlsFp2Add.Coefficients.values agree).trans a.x
  · have y := b.value
    rw [a.point] at y
    change readCoordinate out.mem (coordinateArea (pointAddr c.cpu) 1).base =
      (if !(atInfinity (originalPoint c.cpu)) then readCoordinate s.mem (temporary (pointAddr c.cpu)).base
        else readCoordinate s.mem (coordinateArea (pointAddr c.cpu) 1).base) at y
    rw [y,a.y,a.oldY]
    cases e : atInfinity (originalPoint c.cpu) <;>
      simp only [expectedY,e,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false]
  · intro p noFrame noPoint
    exact (side p (fun h => noPoint (coordinate_inside c.pointValid 1 p h))).trans (a.frame p noFrame noPoint)
  · intro p h
    exact (side p (fun collide => c.stackPoint p ⟨saved_inside c h,coordinate_inside c.pointValid 1 p collide⟩)).trans
      (a.savedFrame p h)

def yBound : Nat := negBound + 69

theorem through_y {base : Address} (c d : Invocation base) (same : SamePublic c.cpu d.cpu) :
    ∃ left right events, events.length ≤ yBound ∧
      LinkedExecution (imageAt base) c.cpu events left ∧ ThroughY c left ∧
      LinkedExecution (imageAt base) d.cpu events right ∧ ThroughY d right := by
  obtain ⟨s,t,before,elapsed,aL,oL,aR,oR⟩ := through_neg c d same
  have L := run_selection c aL true _ oL.pc oL.live oL.point oL.mask
  have R := run_selection d aR true _ oR.pc oR.live oR.point oR.mask
  have pubSP : s.sp = t.sp := by rw [oL.stack,oR.stack,same.sp]
  have pubPoint : s.readReg64 .x19 = t.readReg64 .x19 := by rw [oL.point,oR.point,same.point]
  have agreed := R.1
  rw [← pubSP,← pubPoint] at agreed
  have len : (selectionEvents base s.sp (s.readReg64 .x19) true).length = 69 := rfl
  have bound : (before ++ selectionEvents base s.sp (s.readReg64 .x19) true).length ≤ yBound := by
    rw [List.length_append,len,yBound]
    omega
  exact ⟨selectionState true s,selectionState true t,_,bound,aL.append L.1,after_select_y c oL L.2,
    aR.append agreed,after_select_y d oR R.2⟩

structure ThroughZ {base : Address} (c : Invocation base) (out : State) : Prop where
  pc : out.pc = base+352#64
  platform : PlatformFrame c.cpu out
  stack : out.sp = c.cpu.sp-288#64
  live : out.status = .Running
  point : readState out.mem (pointAddr c.cpu) = reference (originalPoint c.cpu)
  frame : ∀ p, ¬(frame c.cpu).Contains p → ¬(pointArea c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p
  savedFrame : ∀ p, (saved c.cpu).Contains p → out.mem.cells p = (headState c.cpu).mem.cells p

theorem after_normalization {base : Address} (c : Invocation base) {s t : State}
    (prior : ThroughY c s) (after : Normalized c s t (!(atInfinity (originalPoint c.cpu)))) : ThroughZ c t := by
  have coordinate (i : Fin 3) (which : i.val < 2) :
      readCoordinate t.mem (coordinateArea (pointAddr c.cpu) i).base =
        readCoordinate s.mem (coordinateArea (pointAddr c.cpu) i).base := by
    apply congrArg BlsFp2Add.Coefficients.values
    apply fp2_bytes_agree _ _ (coordinate_valid c.pointValid i)
    exact fun p h => after.outside p (fun overlap => temporary_disjoint c.pointValid which p ⟨overlap,h⟩)
  refine ⟨after.pc,prior.platform.trans after.platform,after.stack.trans prior.stack,after.live,?_,?_,?_⟩
  · have semantic : plan (originalPoint c.cpu) = reference (originalPoint c.cpu) :=
      plan_eq_reference _ c.canonical
    rw [← semantic,readState,coordinate 0 (by decide),coordinate 1 (by decide),
      prior.x,prior.y]
    have z : readCoordinate t.mem (coordinateArea (pointAddr c.cpu) 2).base = _ := after.value
    rw [z]
    cases e : atInfinity (originalPoint c.cpu) <;>
      simp only [expectedX,expectedY,plan,e,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false]
  · intro p noFrame noPt
    exact (after.outside p (fun h => noPt (coordinate_inside c.pointValid 2 p h))).trans (prior.frame p noFrame noPt)
  · intro p h
    exact (after.outside p (fun z => c.stackPoint p ⟨saved_inside c h,coordinate_inside c.pointValid 2 p z⟩)).trans
      (prior.savedFrame p h)

def zBound : Nat := yBound + 19

theorem through_z {base : Address} (c d : Invocation base) (same : SamePublic c.cpu d.cpu) :
    ∃ left right events, events.length ≤ zBound ∧
      LinkedExecution (imageAt base) c.cpu events left ∧ ThroughZ c left ∧
      LinkedExecution (imageAt base) d.cpu events right ∧ ThroughZ d right := by
  obtain ⟨s,t,before,elapsed,pL,yL,pR,yR⟩ := through_y c d same
  have weights {c : Invocation base} {s : State} (x : ThroughY c s) :
      ∀ p, (oneArea base).Contains p → s.mem.cells p = c.cpu.mem.cells p :=
    fun p h => x.frame p (fun f => c.noConstantWrite p (.inr f) (.inr (.inl h)))
      (fun z => c.noConstantWrite p (.inl z) (.inr (.inl h)))
  obtain ⟨left,pathL,rL⟩ := normalize_stage c pL yL.pc yL.live yL.point _ yL.mask (weights yL)
  obtain ⟨right,pathR,rR⟩ := normalize_stage d pR yR.pc yR.live yR.point _ yR.mask (weights yR)
  have stack : s.sp = t.sp := by rw [yL.stack,yR.stack,same.sp]
  have points : pointAddr c.cpu = pointAddr d.cpu := same.point
  rw [← stack,← points] at pathR
  have len : (zEventSchedule base s.sp (pointAddr c.cpu)).length = 19 := rfl
  have bound : (before ++ zEventSchedule base s.sp (pointAddr c.cpu)).length ≤ zBound := by
    rw [List.length_append,len,zBound]
    omega
  exact ⟨left,right,_,bound,pL.append pathL,after_normalization c yL rL,pR.append pathR,after_normalization d yR rR⟩

end Crypto.BlsPsi2.ARM64
