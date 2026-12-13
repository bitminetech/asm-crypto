import Proofs.BlsPsi2.ARMPlatform
import Proofs.BlsPsi2.ARMScaleAdmission

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.BlsFp2Mul (read_field_agree coeffs)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)

structure ScaleArgs (base : Address) (s e origin : State) : Prop where
  dest : e.readReg64 .x2 = (pointArea origin).base+192#64
  source : e.readReg64 .x0 = (scratch origin).base
  scalar : e.readReg64 .x1 = (scalarArea base).base
  stack : e.sp = origin.sp-288#64
  link : e.readReg64 .lr = base+152#64
  memory : e.mem = s.mem
  point : e.readReg64 .x19 = origin.readReg64 .x0
  mask : e.readReg64 .x20 = s.readReg64 .x20
  platform : PlatformFrame s e

attribute [local irreducible] atCall in
theorem scale_arguments {base : Address} {s : State} {c : Invocation base} (done : ThroughAffine c s) :
    ScaleArgs base s (scaleEntry s) c.cpu := by
  let e := scaleEntry s
  let ready := atCall .multiply s
  have steps := setup_effect .multiply s
  refine ⟨?_,?_,?_,(childStack .multiply s).trans (steps.stack.trans done.stack),?_,
    (childMemory .multiply s).trans steps.memory,?_,?_,?_⟩
  · rw [show e.readReg64 .x2 = ready.readReg64 .x2 from childReg .multiply s 2#5 (by decide),show ready.readReg64 .x2 = _ from steps.dst,done.point]
    rfl
  · rw [show e.readReg64 .x0 = ready.readReg64 .x0 from childReg .multiply s 0#5 (by decide),
      show ready.readReg64 .x0 = _ from steps.src,done.stack,scratch_shape]
    exact BitVec.add_zero _
  · rw [show e.readReg64 .x1 = ready.readReg64 .x1 from childReg .multiply s 1#5 (by decide),
      steps.scalar rfl,done.pc]
    change base+136#64+BitVec.ofInt 64 (arm64ScalarDelta-136) = base+BitVec.ofInt 64 arm64ScalarDelta
    rw [BitVec.add_assoc]
    rfl
  · rw [show e.readReg64 .lr = ready.pc+4#64 from childLink .multiply s,call_site .multiply done.pc,BitVec.add_assoc]
    rfl
  · exact (childReg .multiply s 19#5 (by decide)).trans
      ((steps.keeps .x19 (by decide) (by decide) (by decide)).trans done.point)
  · exact (childReg .multiply s 20#5 (by decide)).trans (steps.keeps .x20 (by decide) (by decide) (by decide))

  · exact entered_platform .multiply s

structure ThroughScale {base : Address} (c : Invocation base) (out : State) : Prop where
  point : out.readReg64 .x19 = c.cpu.readReg64 .x0
  platform : PlatformFrame c.cpu out
  mask : out.readReg64 .x20 = finiteMask (!(atInfinity (originalPoint c.cpu)))
  stack : out.sp = c.cpu.sp-288#64
  pc : out.pc = base+152#64
  live : out.status = .Running
  x : readCoordinate out.mem (temporary (pointArea c.cpu).base).base =
    scale (BlsG2Affine.reference (originalPoint c.cpu)).1
  y : readCoordinate out.mem ((scratch c.cpu).base+96#64) =
    (BlsG2Affine.reference (originalPoint c.cpu)).2
  frame : ∀ p, ¬(frame c.cpu).Contains p → ¬(temporary (pointArea c.cpu).base).Contains p →
    out.mem.cells p = c.cpu.mem.cells p
  savedFrame : ∀ p, (saved c.cpu).Contains p → out.mem.cells p = (headState c.cpu).mem.cells p

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem after_scale {base : Address} (c : Invocation base) {s out : State}
    (prior : ThroughAffine c s) (result : Scaled (base := base) (scaleEntry s) out) :
    ThroughScale c out := by
  let e := scaleEntry s
  let p := (pointArea c.cpu).base
  have a := scale_arguments prior
  have dst : scaleOutput e = temporary p := by
    change (⟨e.readReg64 .x2,96⟩ : Region) = _
    rw [a.dest]; rfl
  have nested : Scale.stack e = scaleScratch c.cpu := by
    change (⟨e.sp-80#64,80⟩ : Region) = _
    rw [a.stack]
    have shape : scaleScratch c.cpu = ⟨(scaleScratch c.cpu).base,80⟩ := rfl
    rw [shape, scale_scratch_base]
  have keep19 : out.readReg64 .x19 = e.readReg64 .x19 := result.saved 2
  have keep20 : out.readReg64 .x20 = e.readReg64 .x20 := result.saved 3
  have unchanged (q : Address) (hout : ¬(temporary p).Contains q) (hstack : ¬(scaleScratch c.cpu).Contains q) :
      out.mem.cells q = s.mem.cells q := by
    rw [← a.memory]
    exact result.outside q (dst.symm ▸ hout) (nested.symm ▸ hstack)
  refine ⟨keep19.trans a.point,prior.platform.trans (a.platform.trans result.platform),keep20.trans (a.mask.trans prior.mask),result.stack.trans a.stack,
    result.returns.trans a.link,result.live,?_,?_,?_,?_⟩
  · have computed := result.value
    change readCoordinate out.mem (e.readReg64 .x2) =
      BlsFp2MulFp.reference (coeffs e.mem (e.readReg64 .x0)).bytes (readWords e.mem (e.readReg64 .x1)).bytes at computed
    rw [a.dest,a.source,a.scalar,a.memory] at computed
    have constant : (readWords s.mem (scalarArea base).base).value = scalar := by
      have words := read_field_agree (scalarArea base).base c.scalarValid (fun q inside =>
        prior.untouched q (fun hit => c.noConstantWrite q (.inr hit) (.inl inside)))
      rw [words,c.scalarValue]
    have x := congrArg Prod.fst prior.xy
    change (coeffs s.mem (scratch c.cpu).base).values = (BlsG2Affine.reference (originalPoint c.cpu)).1 at x
    unfold BlsFp2MulFp.reference at computed
    simp only [BlsFp2Add.Coefficients.bytes,ofLE_words,constant] at computed
    rw [← x]
    exact computed
  · let y := (scratch c.cpu).base+96#64
    have bound : 96+96 ≤ (scratch c.cpu).bytes := by change 96+96 ≤ 192; decide
    have yBounds : (BlsFp6Neg.fp2Region y).Valid :=
      Crypto.HMACSHA256.regionSlice_valid _ 96 96 (scratch_valid c) bound
    have yHeld (q : Address) (h : (BlsFp6Neg.fp2Region y).Contains q) : (scratch c.cpu).Contains q :=
      Crypto.HMACSHA256.regionSlice_inside _ 96 96 (scratch_valid c) bound q h
    have agree := fp2_bytes_agree out.mem s.mem yBounds (fun q h => unchanged q
      (fun hit => c.stackPoint q ⟨scratch_inside c (yHeld q h),coordinate_inside c.pointValid 2 q hit⟩)
      (fun hit => Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ (frame_valid c)
        (by change 1472+80 ≤ 1552; decide) (by change 1552+192 ≤ 1840; decide) q ⟨hit,yHeld q h⟩))
    exact (congrArg BlsFp2Add.Coefficients.values agree).trans (congrArg Prod.snd prior.xy)
  · intro q outer out
    exact (unchanged q out (fun h => outer (scale_scratch_inside c h))).trans (prior.untouched q outer)
  · intro q h
    have apart : (scaleScratch c.cpu).Disjoint (saved c.cpu) :=
      Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ (frame_valid c)
        (by change 1472+80 ≤ 1744; decide) (by change 1744+96 ≤ 1840; decide)
    exact (unchanged q (fun hit => c.stackPoint q ⟨saved_inside c h,coordinate_inside c.pointValid 2 q hit⟩)
      (fun hit => apart q ⟨hit,h⟩)).trans (prior.savedFrame q h)

def scaleBound : Nat := affineBound + 4 + scaleSteps

theorem through_scale {base : Address} (c d : Invocation base) (same : SamePublic c.cpu d.cpu) :
    ∃ left right events, events.length ≤ scaleBound ∧
      LinkedExecution (imageAt base) c.cpu events left ∧ ThroughScale c left ∧
      LinkedExecution (imageAt base) d.cpu events right ∧ ThroughScale d right := by
  obtain ⟨s,t,prefixEvents,elapsed,priorL,affineL,priorR,affineR⟩ := through_affine c d same
  have setupL := setup_linked .multiply affineL.pc (priorL.keeps_code (c.loaded .wrapper)) affineL.live
  have setupR := setup_linked .multiply affineR.pc (priorR.keeps_code (d.loaded .wrapper)) affineR.live
  have cL := scale_admitted c priorL affineL
  have cR := scale_admitted d priorR affineR
  have a := scale_arguments affineL
  have b := scale_arguments affineR
  have sameStack : s.sp = t.sp := by rw [affineL.stack,affineR.stack,same.sp]
  have sameCall : Crypto.AES128CTR.ARM64.PublicRegisters BlsFp2MulFpStandard.ARM64.publicEntry
      cL.val.cpu cR.val.cpu := by
    rw [cL.property, cR.property]
    refine ⟨(entered_pc .multiply affineL.pc).trans (entered_pc .multiply affineR.pc).symm,?_,?_⟩
    · rw [a.stack,b.stack,same.sp]
    · intro reg held
      simp only [BlsFp2MulFpStandard.ARM64.publicEntry, List.mem_cons, List.not_mem_nil, or_false] at held
      rcases held with rfl | rfl | rfl | rfl
      · change (scaleEntry s).readReg64 .x0 = (scaleEntry t).readReg64 .x0
        rw [a.source,b.source,scratch_shape,scratch_shape,same.sp]
      · exact a.scalar.trans b.scalar.symm
      · change (scaleEntry s).readReg64 .x2 = (scaleEntry t).readReg64 .x2
        rw [a.dest,b.dest]
        exact congrArg (·+192#64) same.point
      · exact a.link.trans b.link.symm
  obtain ⟨left,right,events,duration,rL,oL,rR,oR⟩ := scale_paired cL.val cR.val sameCall
  rw [cL.property] at rL oL
  rw [cR.property] at rR oR
  rw [← sameStack] at setupR
  have stepLen : (callEvents .multiply base s.sp).length = 4 := rfl
  have bound : (prefixEvents ++ (callEvents .multiply base s.sp ++ events)).length ≤ scaleBound := by
    rw [List.length_append,List.length_append,stepLen,duration,scaleBound]
    omega
  exact ⟨left,right,prefixEvents ++ (callEvents .multiply base s.sp ++ events),bound,
    priorL.append (setupL.append rL),after_scale c affineL oL,priorR.append (setupR.append rR),after_scale d affineR oR⟩

end Crypto.BlsPsi2.ARM64
