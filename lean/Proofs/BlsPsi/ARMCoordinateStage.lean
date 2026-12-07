import Proofs.BlsPsi.ARMProduct

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsPsi2 (readCoordinate)
open Crypto.BlsPsi2.ARM64 (PlatformFrame)
open Crypto.HMACSHA256 (regionSlices_disjoint)

structure CoordinateDone {base : Address} (c : Invocation base) (y : Bool) (before out : State) : Prop where
  pc : out.pc = base+BitVec.ofNat 64 (if y then 264 else 204)
  stack : out.sp = c.cpu.sp-384#64
  live : out.status = .Running
  input : out.readReg64 .x20 = c.cpu.readReg64 .x0
  output : out.readReg64 .x19 = c.cpu.readReg64 .x1
  mask : out.readReg64 .x22 = BlsPsi2.finiteMask (!(BlsPsi2.atInfinity (originalPoint c.cpu)))
  constant : out.readReg64 .x21 = (multipliersArea base).base
  platform : PlatformFrame c.cpu out
  value : readCoordinate out.mem (out.sp+coordinateOffset y) =
    BlsFp6Mul.product (constantValue y) (conjugate (readCoordinate before.mem (before.sp+coordinateOffset y)))
  other : readCoordinate out.mem (out.sp+coordinateOffset (!y)) =
    readCoordinate before.mem (before.sp+coordinateOffset (!y))
  outside : ∀ p, ¬(frame c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  savedFrame : ∀ p, (saved c.cpu).Contains p → out.mem.cells p = (captured c.cpu).mem.cells p

private theorem scratch_saved_disjoint {base : Address} (c : Invocation base) :
    (scratch c.cpu).Disjoint (saved c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by decide) (by change 1840+96 ≤ 1936; decide)

private theorem mul_saved_disjoint {base : Address} (c : Invocation base) :
    (mulFrame c.cpu).Disjoint (saved c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by decide) (by change 1840+96 ≤ 1936; decide)

private theorem coordinates_apart {base : Address} (c : Invocation base) (y : Bool) :
    (resultCoordinate c.cpu y).Disjoint (resultCoordinate c.cpu (!y)) := by
  cases y
  · exact regionSlices_disjoint _ _ _ _ _ (scratch_valid c) (by decide) (by change 96+96 ≤ 288; decide)
  · exact fun p both =>
      (regionSlices_disjoint (scratch c.cpu) 0 96 96 96 (scratch_valid c) (by decide)
        (by change 96+96 ≤ 288; decide)) p both.symm

theorem coordinate_done {base : Address} (c : Invocation base) {y : Bool} {s mid out : State}
    (start : CoordinateStart c y s)
    (conj : Conjugated c y s mid) (mul : ProductAt c y mid out) : CoordinateDone c y s out := by
  have sp : out.sp = s.sp := mul.stack.trans conj.stack
  refine ⟨mul.pc,sp.trans start.stack,mul.live,mul.x20.trans (conj.x20.trans start.input),
    mul.x19.trans (conj.x19.trans start.output),mul.x22.trans (conj.x22.trans start.mask),
    mul.x21.trans (conj.x21.trans start.constant),start.platform.trans (conj.platform.trans mul.platform),
    ?_,?_,?_,?_⟩
  · rw [sp,← conj.stack,mul.value,conj.stack,conj.result]
  · have otherAddress : (resultCoordinate c.cpu (!y)).base = s.sp+coordinateOffset (!y) := by
      rw [mul_result_shape,start.stack]
    rw [sp,← otherAddress]
    apply congrArg BlsFp2Add.Coefficients.values
    apply BlsFp6Neg.fp2_bytes_agree _ _ (mul_result_valid c (!y))
    intro p inOther
    exact (mul.outside p (fun h => coordinates_apart c y p ⟨h,inOther⟩)
      (fun h => mul_frame_scratch c p ⟨h,mul_result_inside c (!y) inOther⟩)).trans
      (conj.outside p (fun h => mul_result_temp_separate c (!y) p ⟨inOther,h⟩))
  · intro p away
    exact (mul.outside p (fun h => away (scratch_inside c (mul_result_inside c y h)))
      (fun h => away (mul_frame_inside c h))).trans
      ((conj.outside p (fun h => away (scratch_inside c (mul_temp_inside c h)))).trans (start.outside p away))
  · intro p saved
    exact (mul.outside p (fun h => scratch_saved_disjoint c p ⟨mul_result_inside c y h,saved⟩)
      (fun h => mul_saved_disjoint c p ⟨h,saved⟩)).trans
      ((conj.outside p (fun h => scratch_saved_disjoint c p ⟨mul_temp_inside c h,saved⟩)).trans (start.savedFrame p saved))

theorem next_coordinate {base : Address} {c : Invocation base} {s t : State}
    (d : CoordinateDone c false s t) : CoordinateStart c true t :=
  ⟨d.pc,d.stack,d.live,d.input,d.output,d.mask,d.constant,d.platform,d.outside,d.savedFrame⟩

theorem coordinate_paired {base : Address} {c d : Invocation base} {s t : State} {y : Bool} {prior}
    (pathL : LinkedExecution (imageAt base) c.cpu prior s) (pathR : LinkedExecution (imageAt base) d.cpu prior t)
    (same : SamePublic c.cpu d.cpu)
    (l : CoordinateStart c y s) (r : CoordinateStart d y t)
    (validL : BlsFp6Mul.reduced (readCoordinate s.mem (s.sp+coordinateOffset y)))
    (validR : BlsFp6Mul.reduced (readCoordinate t.mem (t.sp+coordinateOffset y))) :
    ∃ outL outR events, events.length ≤ 1227 ∧
      LinkedExecution (imageAt base) s events outL ∧ LinkedExecution (imageAt base) t events outR ∧
      CoordinateDone c y s outL ∧ CoordinateDone d y t outR := by
  obtain ⟨localTrace,n,lc,rc,conjL,conjR⟩ := conjugation_paired pathL pathR same l r validL validR
  have constL (p : Address) (h : constantMember base p) :
      (coordinateConjugated y s).mem.cells p = c.cpu.mem.cells p := by
    have away : ¬(frame c.cpu).Contains p := fun owns => c.noConstantWrite p (.inr owns) h
    exact (conjL.outside p (fun owns => away (scratch_inside c (mul_temp_inside c owns)))).trans (l.outside p away)
  have constR (p : Address) (h : constantMember base p) :
      (coordinateConjugated y t).mem.cells p = d.cpu.mem.cells p := by
    have away : ¬(frame d.cpu).Contains p := fun owns => d.noConstantWrite p (.inr owns) h
    exact (conjR.outside p (fun owns => away (scratch_inside d (mul_temp_inside d owns)))).trans (r.outside p away)
  have valueL : BlsFp6Mul.reduced (readCoordinate (coordinateConjugated y s).mem ((coordinateConjugated y s).sp+192#64)) := by
    rw [conjL.stack,conjL.result]; exact conjugate_reduced _ validL
  have valueR : BlsFp6Mul.reduced (readCoordinate (coordinateConjugated y t).mem ((coordinateConjugated y t).sp+192#64)) := by
    rw [conjR.stack,conjR.result]; exact conjugate_reduced _ validR
  obtain ⟨mulTrace,size,mulL,mulR,resultL,resultR⟩ := multiplication_paired (pathL.append lc) (pathR.append rc) same
    conjL.pc conjR.pc (conjL.stack.trans l.stack) (conjR.stack.trans r.stack)
    (conjL.x21.trans l.constant) (conjR.x21.trans r.constant) conjL.live conjR.live constL constR valueL valueR
  refine ⟨_,_,_,?_,lc.append mulL,rc.append mulR,coordinate_done c l conjL resultL,coordinate_done d r conjR resultR⟩
  rw [List.length_append,size]
  omega

end Crypto.BlsPsi.ARM64
