import Proofs.BlsG2Uncompress.ARMFiniteInput
import Proofs.BlsG2Uncompress.ARMParser
import Proofs.BlsG2Uncompress.ARMDispatchTrace

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (frameMem)

def clearedEncoding (s : State) : FieldElement := highBytes (inputBytes s)

structure ThroughParse (base : Address) (origin out : State) : Prop where
  cursor : Cursor base origin out 0x184
  context : Context base origin out
  status : out.readReg64 .x0 = Crypto.BlsFpFromBytes.status (clearedEncoding origin)
  value : ∀ field, Crypto.BlsFpFromBytes.reference (clearedEncoding origin) = some field →
    (readWords out.mem (parseResult true origin).base).bytes = field
  low : parserInput false origin out = lowBytes (inputBytes origin)
  saved : ∀ p, (saveArea origin).Contains p → out.mem.cells p = (frameMem origin 96#64).cells p
  frame : ∀ p, ¬(frame origin).Contains p → out.mem.cells p = origin.mem.cells p

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2600000 in
private theorem finished_parse {base : Address} (c : Invocation base) {start prepared out : State}
    (enterMemory : start.mem = frameMem c.cpu 96#64)
    (pre : PreparedInput base c.cpu start prepared) {events : List InstructionObservation}
    (parserPath : LinkedExecution (imageAt base) prepared events out)
    (result : ParserOutcome true base c.cpu prepared out) : ThroughParse base c.cpu out := by
  have keeps (p : Address) (outside : ¬(frame c.cpu).Contains p) : start.mem.cells p = c.cpu.mem.cells p := by
    rw [enterMemory]
    exact saved_exterior c p outside
  have inputMatches : parserInput true c.cpu prepared = clearedEncoding c.cpu := pre.fields.1
  have afterOutside (p : Address) (outside : ¬(frame c.cpu).Contains p) :
      out.mem.cells p = prepared.mem.cells p :=
    result.frame p (fun h => outside (local_inside c 1152 176 (by decide) h))
      (fun h => outside (local_inside c 1376 48 (by decide) h))
  have finalContext := pre.context.advance parserPath
    (fun p held => afterOutside p (fun hit => c.separated p (.inr hit) (.inl held)))
    (fun p ⟨kind, held⟩ => afterOutside p (fun hit => c.separated p (.inr hit) (.inr (.inr ⟨kind, held⟩))))
  refine ⟨result.cursor, finalContext, ?_, ?_, ?_, ?_, ?_⟩
  · exact result.status.trans (congrArg Crypto.BlsFpFromBytes.status inputMatches)
  · intro field correct
    exact result.value field (inputMatches.symm ▸ correct)
  · have same : readWords out.mem (parseSource false c.cpu).base =
        readWords prepared.mem (parseSource false c.cpu).base := by
      apply words_of_same_cells _ (local_valid c 1664 48 (by decide)) (Nat.le_refl 48)
      intro p low
      exact result.frame p
        (fun h => local_disjoint c 1152 176 1664 48 (by decide) (by decide) p ⟨h, low⟩)
        (fun h => local_disjoint c 1376 48 1664 48 (by decide) (by decide) p ⟨h, low⟩)
    have pos : (parseSource false c.cpu).base = (rhsArea c.cpu).base + 48#64 := by
      rw [parse_source_base, rhs_base, BitVec.add_assoc]
      rfl
    rw [parserInput, same, pos]
    exact pre.fields.2
  · intro p held
    have noParser : ¬(parserFrame c.cpu).Contains p :=
      fun h => local_disjoint c 1152 176 1728 96 (by decide) (by decide) p ⟨h, held⟩
    have noX : ¬(parseResult true c.cpu).Contains p :=
      fun h => local_disjoint c 1376 48 1728 96 (by decide) (by decide) p ⟨h, held⟩
    have noRhs : ¬(rhsArea c.cpu).Contains p :=
      fun h => local_disjoint c 1616 96 1728 96 (by decide) (by decide) p ⟨h, held⟩
    rw [result.frame p noParser noX, pre.preserved p noRhs, enterMemory]
  · intro p outside
    exact (afterOutside p outside).trans
      ((pre.preserved p (fun h => outside (local_inside c 1616 96 (by decide) h))).trans (keeps p outside))

private theorem finite_cursor {base : Address} {origin out : State} (d : Dispatched base origin out)
    (compressed : (wireHeader origin).getLsbD 7 = true)
    (finite : (wireHeader origin).getLsbD 6 = false) : Cursor base origin out 0x134 := by
  simpa only [lane, laneOffset, compressed, finite, Bool.false_eq_true, if_true, if_false] using d.cursor

theorem paired_through_parse {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (compressed : (wireHeader a.cpu).getLsbD 7 = true)
    (finite : (wireHeader a.cpu).getLsbD 6 = false) :
    ∃ outA outB events, events.length ≤ 33 + Crypto.BlsFpFromBytes.StandardARM64.stepBound ∧
      LinkedExecution (imageAt base) a.cpu events outA ∧ LinkedExecution (imageAt base) b.cpu events outB ∧
      ThroughParse base a.cpu outA ∧ ThroughParse base b.cpu outB := by
  obtain ⟨entryA, entryB, head, headBound, headerA, headerB, dispA, dispB⟩ := paired_dispatch a b same
  have wire := same_wire_header same
  obtain ⟨p, prepareA, prepA⟩ := prepare_input_traced a (finite_cursor dispA compressed finite) dispA.context
  obtain ⟨q, prepareB, prepB⟩ :=
    prepare_input_traced b (finite_cursor dispB (wire ▸ compressed) (wire ▸ finite)) dispB.context
  have prepareTrace : prepareEncodingEvents base a.cpu = prepareEncodingEvents base b.cpu := by
    have stack : workingStack a.cpu = workingStack b.cpu := congrArg (· - 496#64) same.stack
    simp only [prepareEncodingEvents, stack, same.inputAddress]
  have encodings : parserInput true a.cpu p = parserInput true b.cpu q := by
    change (readWords p.mem (rhsArea a.cpu).base).bytes = (readWords q.mem (rhsArea b.cpu).base).bytes
    rw [prepA.fields.1, prepB.fields.1, same.encoding]
  obtain ⟨outA, outB, tail, tailBound, parseA, parseB, resultA, resultB⟩ :=
    paired_parse_effect true a b prepA.cursor prepB.cursor prepA.context prepB.context same.stack encodings
  refine ⟨outA, outB, _, ?_, (headerA.append prepareA).append parseA,
    (headerB.append (prepareTrace.symm ▸ prepareB)).append parseB,
    finished_parse a dispA.memory prepA parseA resultA, finished_parse b dispB.memory prepB parseB resultB⟩
  rw [List.length_append, List.length_append]
  change head.length + 17 + tail.length ≤ 33 + Crypto.BlsFpFromBytes.StandardARM64.stepBound
  omega

#print axioms paired_through_parse

end Crypto.BlsG2Uncompress.ARM64
