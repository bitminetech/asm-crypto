import Proofs.BlsG1Add.ARMStandardFront
import Proofs.BlsG1Add.ARMStandardResultCopy

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG1Add.Standard.ARM64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.ARM64
open Crypto.BlsG1Double (Operation)
open Arm64 (State)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsG1Double (pointRegion pointValue)
open Crypto.BlsFp2Mul (fieldRegion read_field_agree)
open Crypto.BlsFp12Conjugate (slices_disjoint)

structure SerialTranscript (base : Word) (start out : State) (events : List InstructionObservation) : Prop where
  parts : ∃ selectorEntry tail prep front select copy leave,
    FrontTranscript base start front ∧
    AtSelector base start selectorEntry 8 ∧
    SelectorTranscript base selectorEntry select ∧
    tail = selectorOutput (readyLoop selectorEntry) ∧
    Replay (Image.wrapper.program base) tail selectorResultCopy copy prep ∧
    (∃ c : Invocation base, c.cpu = start ∧ ResultCopyReady c tail ∧ CanReturn c prep) ∧
    Replay (Image.wrapper.program base) prep release leave out ∧
    events = front ++ select ++ copy ++ leave

structure SerialResult {base : Word} (c : Invocation base) (out : State) : Prop where
  value : pointValue out.mem (layout c.cpu).destination =
    reference (firstPoint c.cpu) (secondPoint c.cpu)
  status : out.readReg64 .x0 = 0#64
  caller : BlsG1Double.ARM64.ReturnFacts c.cpu out
  exterior : ∀ p, ¬(stackRegion c.cpu).Contains p → ¬(pointRegion (layout c.cpu).destination).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem prepare_return {base : Word} (c : Invocation base) {s tail copied : State}
    {events bytes : List InstructionObservation} (front : Front c s)
    (selected : FamilyPath base s events tail)
    (result : SelectorFinished c s tail (firstPoint c.cpu) (secondPoint c.cpu))
    (copy : FamilyPath base tail bytes copied) (written : ResultCopyDone c tail copied) : CanReturn c copied := by
  have combined := selected.append copy
  have preserved (p : Word) (out : ¬(pointRegion (layout c.cpu).destination).Contains p)
      (work : ¬(pointRegion (layout c.cpu).work).Contains p)
      (generic : ¬(pointRegion ((layout c.cpu).work+576#64)).Contains p) : copied.mem.cells p = s.mem.cells p :=
    (written.frame p out).trans (result.frame p generic work)
  have pool (op : Operation) (p : Word) (inPool : (constantPool base op).Contains p) : copied.mem.cells p = s.mem.cells p := by
    refine preserved p (fun h => c.outPool op p ⟨h,inPool⟩) ?_ ?_
    · exact fun h => c.stackPool op p ⟨point_inside c 0 (by decide) p (by simpa using h),inPool⟩
    · exact fun h => c.stackPool op p ⟨point_inside c 576 (by decide) p h,inPool⟩
  have ctx : Context base c.cpu copied := by
    refine ⟨fun p => (combined.keeps_permissions p).trans (front.ready.ctx.perms p),
      fun p n read => family_keeps_read combined p n (front.ready.ctx.readable p n read), ?_, ?_⟩
    · intro op
      rw [← front.ready.ctx.modulus op]
      have extent : (fieldRegion (constantPool base op).base).Valid := by
        have f := c.poolValid op
        have size : 48 ≤ (constantPool base op).bytes := by cases op <;> simp [constantPool]
        change (constantPool base op).base.toNat + (constantPool base op).bytes ≤ 2^64 at f
        change (constantPool base op).base.toNat + 48 ≤ 2^64
        omega
      apply read_field_agree _ extent
      intro p h
      apply pool op
      have size : 48 ≤ (constantPool base op).bytes := by cases op <;> simp [constantPool]
      change (constantPool base op).base.toNat ≤ p.toNat ∧ p.toNat < (constantPool base op).base.toNat+48 at h
      change (constantPool base op).base.toNat ≤ p.toNat ∧ p.toNat < (constantPool base op).base.toNat+(constantPool base op).bytes
      omega
    · rw [← front.ready.ctx.inverse]
      apply read64_eq_of_cells
      intro j
      apply pool .mul
      rw [show 48#64 = BitVec.ofNat 64 48 by rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ (c.poolValid .mul) _ (by change 48+j.val < 56; have := j.isLt; omega)
  refine ⟨written.stack.trans result.stack,written.pc,written.live,(fun i => combined.keeps_code (front.ready.code i)), ctx, ?_⟩
  intro p saved
  have out : ¬(pointRegion (layout c.cpu).destination).Contains p :=
    fun hit => c.stackOutput p ⟨saved_inside c p saved, hit⟩
  have work : ¬(pointRegion (layout c.cpu).work).Contains p := by
    have earlier : pointRegion (layout c.cpu).work = BlsFp12Conjugate.slice (stackRegion c.cpu) 608 144 := by
      simpa using point_slice c.cpu 0
    intro hit
    rw [earlier] at hit
    rw [saved_slice] at saved
    exact slices_disjoint _ 608 144 1328 96 c.stackValid (by decide)
      (by change _ ≤ 1424; decide) (by decide) (by decide) p ⟨hit, saved⟩
  have generic : ¬ (pointRegion ((layout c.cpu).work+576#64)).Contains p := by
    intro hit
    rw [point_slice] at hit
    rw [saved_slice] at saved
    exact slices_disjoint _ (608+576) 144 1328 96 c.stackValid (by decide) (by change _ ≤ 1424; decide)
      (by decide) (by decide) p ⟨hit,saved⟩
  exact (preserved p out work generic).trans (front.saved p saved)

private theorem copy_ready {base : Word} (c : Invocation base) {s tail : State}
    {events : List InstructionObservation} (front : Front c s)
    (selected : FamilyPath base s events tail)
    (result : SelectorFinished c s tail (firstPoint c.cpu) (secondPoint c.cpu)) : ResultCopyReady c tail := by
  refine ⟨result.ret,result.stack,result.output,result.live,selected.keeps_code (front.ready.code .wrapper),?_,?_⟩
  · intro i
    apply family_keeps_read selected
    apply front.ready.ctx.readable
    exact caller_region_read _ _ (point_valid c 576 (by decide))
      (fun p hit => c.readStack p (point_inside c 576 (by decide) p hit)) _ _
      (by change _ ≤ 144; have := i.isLt; omega)
  · intro i
    have permitted := front.ready.ctx.writable _ _
      (caller_region_write _ _ c.outputValid c.writeOutput (8*(i.val : Nat)) 8
        (by change _ ≤ 144; have := i.isLt; omega))
    apply (allPerm_true_iff _ _ _ _).mpr
    intro j hj
    rw [selected.keeps_permissions]
    exact (allPerm_true_iff _ _ _ _).mp permitted j hj

private theorem close_serial {base : Word} (c : Invocation base) (s tail : State)
    (first seen : List InstructionObservation)
    (head : FamilyPath base c.cpu first s) (front : Front c s)
    (headTrace : FrontTranscript base c.cpu first)
    (selected : FamilyPath base s seen tail)
    (result : SelectorFinished c s tail (firstPoint c.cpu) (secondPoint c.cpu))
    (selectorTrace : SelectorTranscript base s seen) (endState : tail = selectorOutput (readyLoop s)) :
    ∃ out events, FamilyPath base c.cpu events out ∧ SerialTranscript base c.cpu out events ∧ SerialResult c out := by
  have ready := copy_ready c front selected result
  obtain ⟨copy,read,write,copied⟩ := copy_result_path c ready
  have restoredCaller := prepare_return c front selected result write copied
  obtain ⟨leave,returned,exit⟩ := finish_path c restoredCaller
  have correctness := finish_result c restoredCaller
  refine ⟨_,_,((head.append selected).append write).append exit,
    ⟨s,tail,_,first,seen,copy,leave,headTrace,front.ready,selectorTrace,endState,read,
      ⟨c,rfl,ready,restoredCaller⟩,returned,rfl⟩,
    ⟨?_,correctness.2.2,correctness.1,?_⟩⟩
  · rw [correctness.2.1,copied.point]
    exact result.value
  · intro p stack out
    rw [correctness.2.1,copied.frame p out]
    refine (result.frame p (fun h => stack (point_inside c 576 (by decide) p h))
      (fun h => stack (point_inside c 0 (by decide) p (by simpa using h)))).trans ?_
    exact front.outside p stack

theorem serial {base : Word} (c : Invocation base) :
    ∃ out events, FamilyPath base c.cpu events out ∧ SerialTranscript base c.cpu out events ∧ SerialResult c out := by
  obtain ⟨s, first, head, front, headTrace⟩ := run_front c
  obtain ⟨seen, selected, result, selectorTrace⟩ :=
    run_selector c (s := s) front.ready (p := firstPoint c.cpu) (q := secondPoint c.cpu) front.input front.one
  exact close_serial c s (selectorOutput (readyLoop s)) first seen
    head front headTrace selected result selectorTrace rfl

end Crypto.BlsG1Add.Standard.ARM64
