import Proofs.BlsPsi2.ARMPlatform
import Proofs.BlsPsi2.ARMThroughX
import Proofs.BlsPsi2.ARMNegChild
import Proofs.BlsG2Neg.ARM64Result

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords publicArgs)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)
open Crypto.BlsFp2Mul (read_field_agree)
open Crypto.BlsFp2Neg (coefficients_reference)
open Crypto.BlsFp6Neg (fp2_bytes_agree)
open Crypto.BlsFp6MulV (representative)
open Crypto.AES128CTR.ARM64 (PublicRegisters)

def negEntry (s : State) := childEntry .negate s

def yScratch (s : State) : Region := Crypto.HMACSHA256.regionSlice (scratch s) 96 96

theorem y_scratch_valid {base : Address} (c : Invocation base) : (yScratch c.cpu).Valid :=
  Crypto.HMACSHA256.regionSlice_valid _ _ _ (scratch_valid c) (by change 96+96 ≤ 192; decide)

theorem y_scratch_inside {base : Address} (c : Invocation base) {p : Address} :
    (yScratch c.cpu).Contains p → (scratch c.cpu).Contains p :=
  Crypto.HMACSHA256.regionSlice_inside _ _ _ (scratch_valid c) (by change 96+96 ≤ 192; decide) p

structure NegArgs (base : Address) (s e origin : State) : Prop where
  dest : e.readReg64 .x1 = (pointAddr origin)+192#64
  source : e.readReg64 .x0 = (yScratch origin).base
  stack : e.sp = origin.sp-288#64
  link : e.readReg64 .lr = base+220#64
  memory : e.mem = s.mem
  point : e.readReg64 .x19 = origin.readReg64 .x0
  mask : e.readReg64 .x20 = s.readReg64 .x20
  platform : PlatformFrame s e

attribute [local irreducible] atCall in
theorem neg_arguments {base : Address} {s : State} {c : Invocation base} (done : ThroughX c s) :
    NegArgs base s (negEntry s) c.cpu := by
  let e := negEntry s
  let ready := atCall .negate s
  have steps := setup_effect .negate s
  refine ⟨?_,?_,(childStack .negate s).trans (steps.stack.trans done.stack),?_,
    (childMemory .negate s).trans steps.memory,?_,?_,?_⟩
  · rw [show e.readReg64 .x1 = ready.readReg64 .x1 from childReg .negate s 1#5 (by decide),show ready.readReg64 .x1 = _ from steps.dst,done.point]
    rfl
  · rw [show e.readReg64 .x0 = ready.readReg64 .x0 from childReg .negate s 0#5 (by decide),
      show ready.readReg64 .x0 = _ from steps.src,done.stack,yScratch,scratch_shape]
    rfl
  · rw [show e.readReg64 .lr = ready.pc+4#64 from childLink .negate s,call_site .negate done.pc,BitVec.add_assoc]
    rfl
  · exact (childReg .negate s 19#5 (by decide)).trans
      ((steps.keeps .x19 (by decide) (by decide) (by decide)).trans done.point)
  · exact (childReg .negate s 20#5 (by decide)).trans (steps.keeps .x20 (by decide) (by decide) (by decide))

  · exact entered_platform .negate s

theorem neg_input_area {base : Address} {s : State} (c : Invocation base) (done : ThroughX c s) :
    negInput (negEntry s) = yScratch c.cpu := by
  change (⟨(negEntry s).readReg64 .x0,96⟩ : Region) = _
  rw [(neg_arguments done).source]
  rfl

theorem neg_output_area {base : Address} {s : State} (c : Invocation base) (done : ThroughX c s) :
    negOutput (negEntry s) = temporary (pointAddr c.cpu) := by
  change (⟨(negEntry s).readReg64 .x1,96⟩ : Region) = _
  rw [(neg_arguments done).dest]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem neg_admitted {base : Address} {s : State} {events} (c : Invocation base)
    (run : LinkedExecution (imageAt base) c.cpu events s) (done : ThroughX c s) :
    NegEntry (negateAt base) (negEntry s) := by
  let entry := negEntry s
  have a := neg_arguments done
  have step := setup_linked .negate done.pc (run.keeps_code (c.loaded .wrapper)) done.live
  have path := run.append step
  have src := neg_input_area c done
  have dst := neg_output_area c done
  have inPoint {p : Address} (inside : (negOutput entry).Contains p) : (pointArea c.cpu).Contains p := by
    have member : (temporary (pointAddr c.cpu)).Contains p := dst ▸ inside
    exact coordinate_inside c.pointValid 2 p member
  have inFrame {p : Address} (inside : (negInput entry).Contains p) : (frame c.cpu).Contains p :=
    scratch_inside c (y_scratch_inside c (src ▸ inside))
  have readPool {p : Address} (hit : (Neg.modulusRegion (negateAt base)).Contains p) : constantMember base p :=
    .inr (.inr (.inr (.inr hit)))
  refine {
    pc := entered_pc .negate done.pc,
    live := (childLive .negate s).trans ((setup_effect .negate s).live.trans done.live),
    loaded := path.keeps_code (c.loaded .negate),
    inputValid := src.symm ▸ y_scratch_valid c, outputValid := dst.symm ▸ coordinate_valid c.pointValid 2,
    poolValid := c.negPoolValid, apart := fun p h => c.stackPoint p ⟨inFrame h.2,inPoint h.1⟩,
    poolApart := fun p h => c.noConstantWrite p (.inl (inPoint h.1)) (readPool h.2),
    readInput := fun p h => keeps_read path p 1 (c.readStack p (inFrame h)),
    writeOutput := fun p h => keeps_write path p 1 (c.writePoint p (inPoint h)),
    readPool := fun p h => keeps_read path p 1 (c.readConstants p (readPool h)),
    modulus := ?_, canonical := ?_
  }
  · rw [a.memory]
    rw [read_field_agree (Neg.modulusRegion (negateAt base)).base c.negPoolValid (fun p h =>
      done.frame p (fun stack => c.noConstantWrite p (.inr stack) (readPool h))
        (fun point => c.noConstantWrite p (.inl point) (readPool h)))]
    exact c.negPool
  · change BlsFp6Mul.reduced (readCoordinate entry.mem (entry.readReg64 .x0))
    rw [a.memory,a.source]
    change BlsFp6Mul.reduced (readCoordinate s.mem ((scratch c.cpu).base+96#64))
    rw [done.y]
    exact ⟨BlsFpSqrt.fromFp_canonical _,BlsFpSqrt.fromFp_canonical _⟩

structure ThroughNeg {base : Address} (c : Invocation base) (out : State) : Prop where
  pc : out.pc = base+220#64
  point : out.readReg64 .x19 = c.cpu.readReg64 .x0
  platform : PlatformFrame c.cpu out
  mask : out.readReg64 .x20 = finiteMask (!(atInfinity (originalPoint c.cpu)))
  stack : out.sp = c.cpu.sp-288#64
  live : out.status = .Running
  x : readCoordinate out.mem (coordinateArea (pointAddr c.cpu) 0).base = expectedX (originalPoint c.cpu)
  y : readCoordinate out.mem (temporary (pointAddr c.cpu)).base = negate (BlsG2Affine.reference (originalPoint c.cpu)).2
  oldY : readCoordinate out.mem (coordinateArea (pointAddr c.cpu) 1).base = representative (originalPoint c.cpu).y
  frame : ∀ p, ¬(frame c.cpu).Contains p → ¬(pointArea c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p
  savedFrame : ∀ p, (saved c.cpu).Contains p → out.mem.cells p = (headState c.cpu).mem.cells p

private theorem coefficient_neg_value (x : BlsFp2Add.Coefficients) (bound : x.canonical) :
    (BlsFp2Neg.negateCoefficients x).values = negate x.values := by
  rw [coefficients_reference _ bound]
  change (BlsFpNeg.reference x.c0.bytes,BlsFpNeg.reference x.c1.bytes) =
    (coefficientNeg x.c0.value,coefficientNeg x.c1.value)
  apply Prod.ext
  · have first := (BlsFpNeg.neg_mask_eq_reference x.c0.bytes (by unfold BlsFpNeg.Valid; rw [ofLE_words]; exact bound.1)).symm
    simpa only [coefficientNeg,ofLE_words] using first
  · have second := (BlsFpNeg.neg_mask_eq_reference x.c1.bytes (by unfold BlsFpNeg.Valid; rw [ofLE_words]; exact bound.2)).symm
    simpa only [coefficientNeg,ofLE_words] using second

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
theorem after_neg {base : Address} {s t : State} (c : Invocation base) (prior : ThroughX c s)
    (ready : NegEntry (negateAt base) (negEntry s)) (result : Negated (negEntry s) t) :
    ThroughNeg c t := by
  let entry := negEntry s
  have a := neg_arguments prior
  have dst := neg_output_area c prior
  have untouched (p : Address) (h : ¬(temporary (pointAddr c.cpu)).Contains p) : t.mem.cells p = s.mem.cells p :=
    (result.outside p (dst.symm ▸ h)).trans (congrArg (fun m => m.cells p) a.memory)
  have coordinate (i : Fin 3) (priorXY : i.val < 2) :
      readCoordinate t.mem (coordinateArea (pointAddr c.cpu) i).base =
        readCoordinate s.mem (coordinateArea (pointAddr c.cpu) i).base := by
    apply congrArg BlsFp2Add.Coefficients.values
    apply fp2_bytes_agree _ _ (coordinate_valid c.pointValid i)
    exact fun p h => untouched p (fun z => temporary_disjoint c.pointValid priorXY p ⟨z,h⟩)
  refine ⟨result.returns.trans a.link,(result.saved.regs 19#5 (by decide)).trans a.point,
    prior.platform.trans (a.platform.trans (platform_of_x18 (result.saved.regs 18#5 (by decide))
      result.saved.vectors result.saved.fpsr result.saved.threadPointer)),
    (result.saved.regs 20#5 (by decide)).trans (a.mask.trans prior.mask),result.stack.trans a.stack,
    result.live,(coordinate 0 (by decide)).trans prior.x,?_,(coordinate 1 (by decide)).trans prior.oldY,?_,?_⟩
  · have value := Crypto.BlsG2Neg.ARM64.read_written_coordinate entry.mem (entry.readReg64 .x1)
      (BlsFp2Neg.negateCoefficients (BlsFp2NegStandard.ARM64.readCoefficients entry.mem (entry.readReg64 .x0)))
    have got := (congrArg BlsFp2Add.Coefficients.values value).trans (coefficient_neg_value _ ready.canonical)
    rw [← result.memory,a.dest,a.memory,a.source] at got
    change readCoordinate t.mem _ = negate (readCoordinate s.mem ((scratch c.cpu).base+96#64)) at got
    exact got.trans (congrArg negate prior.y)
  · intro p outside pt
    exact (untouched p (fun h => pt (coordinate_inside c.pointValid 2 p h))).trans (prior.frame p outside pt)
  · intro p h
    exact (untouched p (fun z => c.stackPoint p ⟨saved_inside c h,coordinate_inside c.pointValid 2 p z⟩)).trans
      (prior.savedFrame p h)

def negBound : Nat := xBound + 63

theorem through_neg {base : Address} (c d : Invocation base) (same : SamePublic c.cpu d.cpu) :
    ∃ left right events, events.length ≤ negBound ∧
      LinkedExecution (imageAt base) c.cpu events left ∧ ThroughNeg c left ∧
      LinkedExecution (imageAt base) d.cpu events right ∧ ThroughNeg d right := by
  obtain ⟨s,t,preceding,duration,pL,xL,pR,xR⟩ := through_x c d same
  have callL := setup_linked .negate xL.pc (pL.keeps_code (c.loaded .wrapper)) xL.live
  have callR := setup_linked .negate xR.pc (pR.keeps_code (d.loaded .wrapper)) xR.live
  have a := neg_arguments xL
  have b := neg_arguments xR
  have readyL := neg_admitted c pL xL
  have readyR := neg_admitted d pR xR
  have sameStack : s.sp = t.sp := by rw [xL.stack,xR.stack,same.sp]
  have sameCalls : PublicRegisters (publicArgs false) (negEntry s) (negEntry t) := by
    refine ⟨readyL.pc.trans readyR.pc.symm,?_,?_⟩
    · rw [a.stack,b.stack,same.sp]
    · intro r held
      simp [publicArgs] at held
      rcases held with rfl | rfl | rfl
      · change (negEntry s).readReg64 .x0 = (negEntry t).readReg64 .x0
        rw [a.source,b.source,yScratch,yScratch,scratch_shape,scratch_shape,same.sp]
      · change (negEntry s).readReg64 .x1 = (negEntry t).readReg64 .x1
        rw [a.dest,b.dest]
        exact congrArg (·+192#64) same.point
      · exact a.link.trans b.link.symm
  obtain ⟨events,length,rL,eL,rR,eR⟩ := neg_paired readyL readyR sameCalls
  rw [← sameStack] at callR
  have callLen : (callEvents .negate base s.sp).length = 3 := rfl
  have bound : (preceding ++ (callEvents .negate base s.sp ++ events)).length ≤ negBound := by
    rw [List.length_append,List.length_append,length,callLen,negBound]
    omega
  exact ⟨_,_,preceding ++ (callEvents .negate base s.sp ++ events),bound,pL.append (callL.append rL),
    after_neg c xL readyL eL,pR.append (callR.append rR),after_neg d xR readyR eR⟩

end Crypto.BlsPsi2.ARM64
