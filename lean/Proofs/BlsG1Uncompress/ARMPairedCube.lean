import Proofs.BlsG1Uncompress.ARMThroughCube
import Proofs.BlsG1Uncompress.ARMPairedProduct

set_option maxRecDepth 20000

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (FieldElement modulus ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (frameMem)

private theorem finish_cube {base : Address} (c : Invocation base) {parsed sq out : State} {x : FieldElement}
    (p : ThroughParse base c.cpu parsed) (valid : BlsFpFromBytes.reference (clearedEncoding c.cpu) = some x)
    (square : ProductOutcome .square base c.cpu (execute StatusSite.parse.branch parsed) sq)
    (cube : ProductOutcome .cube base c.cpu sq out)
    (context : Context base c.cpu out) : ThroughCube base c.cpu out x := by
  have test := test_status .parse p.cursor p.context
  have xStart : (readWords (execute StatusSite.parse.branch parsed).mem (xArea c.cpu).base).bytes = x := by
    rw [test.2.2]
    exact p.value x valid
  have xSq := square.keep_x c
  have xOut := cube.keep_x c
  have keepProduct (site : ProductSite) {before out : State} (r : ProductOutcome site base c.cpu before out)
      {p : Address} (held : (saveArea c.cpu).Contains p) : out.mem.cells p = before.mem.cells p :=
    r.frame p (fun spill => local_disjoint c 1104 32 1344 96 (by decide) (by decide) p ⟨spill, held⟩)
      (fun result => by
        cases site
        · exact local_disjoint c 1280 48 1344 96 (by decide) (by decide) p ⟨result, held⟩
        · exact local_disjoint c 1184 48 1344 96 (by decide) (by decide) p ⟨result, held⟩)
  have keepFrame (site : ProductSite) {before out : State} (r : ProductOutcome site base c.cpu before out)
      {p : Address} (away : ¬(frame c.cpu).Contains p) : out.mem.cells p = before.mem.cells p :=
    r.frame p (fun spill => away (local_inside c 1104 32 (by decide) spill))
      (fun result => away (site.destination_inside c result))
  refine ⟨cube.cursor, context, ?_, ?_, ?_, ?_⟩
  · rw [xOut, xSq, xStart]
  · change (readWords out.mem (ProductSite.cube.destination c.cpu).base).bytes = _
    rw [cube.output, xSq, xStart]
    change BlsFpMul.referenceBytes (readWords sq.mem (ProductSite.square.destination c.cpu).base).bytes x = cubeBytes x
    rw [square.output]
    change BlsFpMul.referenceBytes (BlsFpMul.referenceBytes
      (readWords (execute StatusSite.parse.branch parsed).mem (xArea c.cpu).base).bytes
      (readWords (execute StatusSite.parse.branch parsed).mem (xArea c.cpu).base).bytes) x = _
    rw [xStart]
    rfl
  · intro address held
    exact (keepProduct .cube cube held).trans ((keepProduct .square square held).trans
      ((congrArg (fun m : Arm64.Memory => m.cells address) test.2.2).trans (p.saved address held)))
  · intro address outside
    exact (keepFrame .cube cube outside).trans ((keepFrame .square square outside).trans
      ((congrArg (fun m : Arm64.Memory => m.cells address) test.2.2).trans (p.frame address outside)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem paired_through_cube {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (compressed : (wireHeader a.cpu).getLsbD 7 = true) (finite : (wireHeader a.cpu).getLsbD 6 = false)
    {x : FieldElement} (validA : BlsFpFromBytes.reference (clearedEncoding a.cpu) = some x) :
    ∃ outA outB events, events.length ≤ 948 + Crypto.BlsFpFromBytes.StandardARM64.stepBound ∧
      LinkedExecution (imageAt base) a.cpu events outA ∧ LinkedExecution (imageAt base) b.cpu events outB ∧
      ThroughCube base a.cpu outA x ∧ ThroughCube base b.cpu outB x := by
  have validB : BlsFpFromBytes.reference (clearedEncoding b.cpu) = some x := by
    rw [clearedEncoding, ← same.encoding, ← clearedEncoding]
    exact validA
  obtain ⟨pa, pb, head, headBound, parseA, parseB, factA, factB⟩ :=
    paired_through_parse a b same compressed finite
  have successA : pa.readReg64 .x0 = 0#64 := by rw [factA.status, BlsFpFromBytes.status, validA]; rfl
  have successB : pb.readReg64 .x0 = 0#64 := by rw [factB.status, BlsFpFromBytes.status, validB]; rfl
  let sa := execute StatusSite.parse.branch pa
  let sb := execute StatusSite.parse.branch pb
  have ta := test_status .parse factA.cursor factA.context
  have tb := test_status .parse factB.cursor factB.context
  have ca : Cursor base a.cpu sa ProductSite.square.call.start := by simpa [StatusSite.target, successA] using ta.2.1
  have cb : Cursor base b.cpu sb ProductSite.square.call.start := by simpa [StatusSite.target, successB] using tb.2.1
  have ctxA := factA.context.advance ta.1 (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) ta.2.2)
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) ta.2.2)
  have ctxB := factB.context.advance tb.1 (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) tb.2.2)
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) tb.2.2)
  have xa : (readWords sa.mem (xArea a.cpu).base).bytes = x := by rw [ta.2.2]; exact factA.value x validA
  have xb : (readWords sb.mem (xArea b.cpu).base).bytes = x := by rw [tb.2.2]; exact factB.value x validB
  have canonicalA : (readWords sa.mem (xArea a.cpu).base).value < modulus := by
    rw [← ofLE_words, xa]; exact parsed_canonical validA
  have canonicalB : (readWords sb.mem (xArea b.cpu).base).value < modulus := by
    rw [← ofLE_words, xb]; exact parsed_canonical validB
  have eventSame : Crypto.ARM64.Imported.instructionObservation StatusSite.parse.branch pa =
      Crypto.ARM64.Imported.instructionObservation StatusSite.parse.branch pb := by
    rw [status_observation .parse factA.cursor factA.context, status_observation .parse factB.cursor factB.context,
      successA, successB, show workingStack a.cpu = workingStack b.cpu from congrArg (· - 304#64) same.stack]
  obtain ⟨qa, qb, square, countSquare, squareA, squareB, sqA, sqB⟩ :=
    paired_product_call .square a b ca cb ctxA ctxB same.stack canonicalA canonicalB
  have ctxSqA := sqA.context ctxA squareA
  have ctxSqB := sqB.context ctxB squareB
  have keepA := sqA.keep_x a
  have keepB := sqB.keep_x b
  obtain ⟨outA, outB, cube, countCube, cubeA, cubeB, cubeFactA, cubeFactB⟩ :=
    paired_product_call .cube a b sqA.cursor sqB.cursor ctxSqA ctxSqB same.stack
      (keepA.symm ▸ canonicalA) (keepB.symm ▸ canonicalB)
  refine ⟨outA, outB, _, ?_, ((parseA.append ta.1).append squareA).append cubeA,
    ((parseB.append (eventSame.symm ▸ tb.1)).append squareB).append cubeB,
    finish_cube a factA validA sqA cubeFactA (cubeFactA.context ctxSqA cubeA),
    finish_cube b factB validB sqB cubeFactB (cubeFactB.context ctxSqB cubeB)⟩
  simp only [List.length_append, List.length_singleton, countSquare, countCube]
  omega

end Crypto.BlsG1Uncompress.ARM64
