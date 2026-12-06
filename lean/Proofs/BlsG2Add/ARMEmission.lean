import Proofs.BlsG2Add.ARMFillPath
import Proofs.BlsG2Add.ARMOutputPath
import Proofs.BlsG2Add.ARMDoubling
import Proofs.BlsG2Add.ARMReturn

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 8000000

namespace Crypto.BlsG2Add.ARM64

open Arm64 (State Reg)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG2Double (pointRegion pointValue Coordinates)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside frameMem)

def genericRegion (s : State) : Region := pointRegion (genericBase (layout s))

theorem generic_region_slice (s : State) :
    genericRegion s = slice (stackRegion s) 2208 288 := by
  change Region.mk (s.sp-1152#64+768#64) 288 = Region.mk (s.sp-2592#64+2208#64) 288
  apply congrArg (fun p => Region.mk p 288)
  bv_omega

theorem generic_valid {base : Word} (c : Invocation base) : (genericRegion c.cpu).Valid := by
  rw [generic_region_slice]
  exact slice_valid _ _ _ c.stackValid (by change _ ≤ 2592; decide) (by decide)

theorem generic_inside {base : Word} (c : Invocation base) (p : Word)
    (hit : (genericRegion c.cpu).Contains p) : (stackRegion c.cpu).Contains p := by
  rw [generic_region_slice] at hit
  exact slice_inside _ _ _ c.stackValid (by change _ ≤ 2592; decide) (by decide) p hit

theorem memory_point_agrees {start out : Arm64.Memory} {src : Word} (valid : (pointRegion src).Valid)
    (same : ∀ p, (pointRegion src).Contains p → out.cells p = start.cells p) :
    pointValue out src = pointValue start src := by
  apply point_agrees
  intro i
  unfold wordAt
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  apply same
  exact caller_region_contains_offset _ valid _ (by change (8 * Fin.val i + Fin.val j : Nat) < 288; have := i.isLt; have := j.isLt; omega)

theorem fill_ready {base : Word} (c : Invocation base) {s t : State} (fill : Filled c s t) :
    SelectionReady t := by
  have work := fill.ready.pointers.work
  have first := fill.ready.pointers.first
  have second := fill.ready.pointers.second
  have dst := fill.ready.pointers.dst
  have generic := fill.genericPointer
  have inf := fill.infinityPointer
  have output : (pointRegion (t.readReg64 .x21)).Valid := dst.symm ▸ c.outputValid
  have doubleValid : (pointRegion (layout c.cpu).work).Valid := by
    change (doubleRegion c.cpu).Valid
    rw [double_region_slice]
    exact slice_valid _ _ _ c.stackValid (by change _ ≤ 2592; decide) (by decide)
  have doubleInside (p : Word) (hit : (pointRegion (layout c.cpu).work).Contains p) :
      (stackRegion c.cpu).Contains p := by
    change (doubleRegion c.cpu).Contains p at hit
    rw [double_region_slice] at hit
    exact slice_inside _ _ _ c.stackValid (by change _ ≤ 2592; decide) (by decide) p hit
  have aligned : t.spAligned = true := by
    change ((t.sp &&& 15#64) == 0#64) = true
    rw [work]
    exact beq_iff_eq.mpr (aligned_sub _ _ (beq_iff_eq.mp c.aligned) (by decide))
  have inputs (r : Reg) (held : r ∈ valueRegisters) : (pointRegion (t.readReg64 r)).Valid := by
    simp only [valueRegisters,List.mem_cons,List.mem_nil_iff,or_false] at held
    rcases held with rfl | rfl | rfl | rfl | rfl
    · exact inf.symm ▸ infinity_valid c
    · change (pointRegion t.sp).Valid
      rw [work]
      exact doubleValid
    · exact generic.symm ▸ generic_valid c
    · exact first.symm ▸ c.sourceValid false
    · exact second.symm ▸ c.sourceValid true
  refine ⟨fill.index,aligned,output,inputs,?_,?_,?_⟩
  · intro r held
    simp only [valueRegisters,List.mem_cons,List.mem_nil_iff,or_false] at held
    rcases held with rfl | rfl | rfl | rfl | rfl
    · rw [dst,inf]
      exact .inr (fun p hit => c.stackOutput p ⟨infinity_inside c p hit.2,hit.1⟩)
    · change t.readReg64 .x21 = t.sp ∨ (pointRegion (t.readReg64 .x21)).Disjoint (pointRegion t.sp)
      rw [dst,work]
      exact .inr (fun p hit => c.stackOutput p ⟨doubleInside p hit.2,hit.1⟩)
    · rw [dst,generic]
      exact .inr (fun p hit => c.stackOutput p ⟨generic_inside c p hit.2,hit.1⟩)
    · rw [dst,first]; exact c.aliases false
    · rw [dst,second]; exact c.aliases true
  · intro r held i
    apply fill.ready.context.readable
    apply caller_region_read _ _ (inputs r held)
    · intro p hit
      simp only [valueRegisters,List.mem_cons,List.mem_nil_iff,or_false] at held
      rcases held with rfl | rfl | rfl | rfl | rfl
      · rw [inf] at hit; exact c.readStack p (infinity_inside c p hit)
      · change (pointRegion t.sp).Contains p at hit
        rw [work] at hit; exact c.readStack p (doubleInside p hit)
      · rw [generic] at hit; exact c.readStack p (generic_inside c p hit)
      · rw [first] at hit; exact c.readSource false p hit
      · rw [second] at hit; exact c.readSource true p hit
    · change _ ≤ 288
      have := i.isLt
      omega
  · intro i
    apply fill.ready.context.writable
    apply caller_region_write _ _ output
    · intro p hit
      rw [dst] at hit
      exact c.writeOutput p hit
    · change _ ≤ 288
      have := i.isLt
      omega

structure Emission {base : Word} (c : Invocation base) (s out : State) (pZero qZero sameX sameY : Bool) : Prop where
  returns : ReturnReady c out
  value : pointValue out.mem (layout c.cpu).destination =
    select pZero qZero sameX sameY (pointValue s.mem (layout c.cpu).first) (pointValue s.mem (layout c.cpu).second)
      (pointValue s.mem (layout c.cpu).work) (pointValue s.mem (genericBase (layout c.cpu)))
  frame : ∀ p, ¬(stackRegion c.cpu).Contains p → ¬(pointRegion (layout c.cpu).destination).Contains p →
    out.mem.cells p = s.mem.cells p

structure EmissionRoute {base : Word} (c : Invocation base) (start middle out : State)
    (events : List InstructionObservation) : Prop where
  parts : ∃ fill writes, Replay (Image.wrapper.program base) start selectArgs fill middle ∧
    SelectRoute base middle 36 writes ∧ events = fill ++ writes
  prepared : Filled c start middle
  endpoint : out = selectedStates middle 36

private theorem selection_payload (t : State) (ready : SelectionReady t)
    (p q d g inf dst : Word) (pZero qZero sameX sameY : Bool)
    (first : t.readReg64 .x19 = p) (second : t.readReg64 .x20 = q)
    (double : t.sp = d) (generic : t.readReg64 .x27 = g)
    (infinityPointer : t.readReg64 .x26 = inf) (dstPointer : t.readReg64 .x21 = dst)
    (rp : t.readReg64 .x24 = mask pZero) (rq : t.readReg64 .x25 = mask qZero)
    (rx : t.readReg64 .x22 = mask (!sameX)) (ry : t.readReg64 .x23 = mask sameY)
    (infinityValue : pointValue t.mem inf = infinity) :
    pointValue (selectedStates t 36).mem dst =
      select pZero qZero sameX sameY (pointValue t.mem p) (pointValue t.mem q) (pointValue t.mem d) (pointValue t.mem g) := by
  apply output_selected (inf := inf) infinityValue
  intro i
  rw [← dstPointer,selection_words t ready i]
  unfold selectedAt selectedWord chooseWord mixWord
  dsimp only
  change t.readReg64 .sp = d at double
  rw [first,second,generic,infinityPointer,rp,rq,rx,ry,double]

attribute [local irreducible] atSelect selectedStates

theorem emit {base : Word} (c : Invocation base) {s : State} {pZero qZero sameX sameY : Bool}
    (located : AtWrapper base c.cpu s 1004)
    (one : (readWords s.mem (oneRegion base).base).value = 2^384%modulus)
    (firstMask : s.readReg64 .x24 = mask pZero) (secondMask : s.readReg64 .x25 = mask qZero)
    (xMask : s.readReg64 .x22 = mask sameX) (yMask : s.readReg64 .x23 = mask sameY)
    (saved : ∀ p, (savedRegion c.cpu).Contains p → s.mem.cells p = (frameMem c.cpu 96#64).cells p) :
    ∃ events, LinkedExecution base s events (selectedStates (atSelect s) 36) ∧
      EmissionRoute c s (atSelect s) (selectedStates (atSelect s) 36) events ∧
      Emission c s (selectedStates (atSelect s) 36) pZero qZero sameX sameY := by
  let t := atSelect s
  let out := selectedStates t 36
  obtain ⟨head, replay, before, fill⟩ := fill_path c located one
  have ready := fill_ready c fill
  obtain ⟨tail, stores, route⟩ := path_selection ready fill.ready.pc fill.ready.live fill.ready.code 36 (by decide)
  have selectedShape := selection_prefix t ready 36 (by decide)
  have dst := fill.ready.pointers.dst
  change t.readReg64 .x21 = _ at dst
  have xmask : t.readReg64 .x22 = mask (!sameX) := by
    rw [fill.projectedX,xMask]
    cases sameX <;> decide
  have written := selection_payload t ready _ _ _ _ _ _ pZero qZero sameX sameY
    fill.ready.pointers.first fill.ready.pointers.second fill.ready.pointers.work fill.genericPointer
    fill.infinityPointer dst (fill.firstMask.trans firstMask) (fill.secondMask.trans secondMask)
    xmask (fill.projectedY.trans yMask) fill.value
  have sourceUnchanged (side : Bool) : pointValue t.mem (source (layout c.cpu) side) =
      pointValue s.mem (source (layout c.cpu) side) :=
    memory_point_agrees (c.sourceValid side) (fun p hit =>
      fill.outside p (fun clash => c.stackSource side p ⟨infinity_inside c p clash,hit⟩))
  have noDouble : (doubleRegion c.cpu).Disjoint (pointRegion (infinityBase (layout c.cpu))) := by
    rw [double_region_slice,infinity_slice]
    exact slices_disjoint _ _ _ _ _ c.stackValid (by decide) (by change _ ≤ 2592; decide) (by decide) (by decide)
  have doubleUnchanged : pointValue t.mem (layout c.cpu).work = pointValue s.mem (layout c.cpu).work := by
    apply memory_point_agrees
    · change (doubleRegion c.cpu).Valid
      rw [double_region_slice]
      exact slice_valid _ _ _ c.stackValid (by change _ ≤ 2592; decide) (by decide)
    · intro p hit
      exact fill.outside p (fun clash => noDouble p ⟨hit,clash⟩)
  have noGeneric : (pointRegion (infinityBase (layout c.cpu))).Disjoint (genericRegion c.cpu) := by
    rw [infinity_slice,generic_region_slice]
    exact slices_disjoint _ _ _ _ _ c.stackValid (by decide) (by change _ ≤ 2592; decide) (by decide) (by decide)
  have genericUnchanged : pointValue t.mem (genericBase (layout c.cpu)) = pointValue s.mem (genericBase (layout c.cpu)) :=
    memory_point_agrees (generic_valid c) (fun p hit => fill.outside p (fun clash => noGeneric p ⟨clash,hit⟩))
  have gains (p : Word) (away : ¬(pointRegion (layout c.cpu).destination).Contains p) :
      out.mem.cells p = t.mem.cells p := by
    rw [selectedShape.memory,loopMemory,dst]
    exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.outputValid p away)
  have context := fill.ready.context.advance c stores (fun p hit => gains p (fun clash => by
    rcases hit with pool | squared
    · exact c.outPool p ⟨clash,pool⟩
    · exact c.outSquared p ⟨clash,squared⟩))
  have noSaved : (pointRegion (infinityBase (layout c.cpu))).Disjoint (savedRegion c.cpu) := by
    rw [infinity_slice,saved_slice]
    exact slices_disjoint _ _ _ _ _ c.stackValid (by decide) (by change _ ≤ 2592; decide) (by decide) (by decide)
  refine ⟨head ++ tail,before.append stores,⟨⟨head,tail,replay,route,rfl⟩,fill,rfl⟩,
    ⟨⟨?_,selectedShape.stack.trans fill.ready.pointers.work,selectedShape.live.trans fill.ready.live,
      LinkedExecution.keeps_code stores fill.ready.code,context,?_⟩,?_,?_⟩⟩
  · change out.pc = _
    rw [selectedShape.pc,fill.ready.pc,if_pos rfl,BitVec.add_assoc]
    rfl
  · intro p hit
    change out.mem.cells p = _
    rw [gains p (fun clash => c.stackOutput p ⟨saved_inside c p hit,clash⟩),
      fill.outside p (fun clash => noSaved p ⟨clash,hit⟩)]
    exact saved p hit
  · change pointValue out.mem _ = _
    rw [← show pointValue t.mem (layout c.cpu).first = pointValue s.mem (layout c.cpu).first from sourceUnchanged false,
      ← show pointValue t.mem (layout c.cpu).second = pointValue s.mem (layout c.cpu).second from sourceUnchanged true,
      ← doubleUnchanged,← genericUnchanged]
    exact written
  · intro p away noOutput
    exact (gains p noOutput).trans (fill.outside p (fun hit => away (infinity_inside c p hit)))

end Crypto.BlsG2Add.ARM64
