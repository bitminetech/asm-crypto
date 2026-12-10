import Proofs.BlsG1Uncompress.ARMThroughParse
import Proofs.BlsG1Uncompress.ARMProduct
import Proofs.BlsG1Uncompress.ARMStatusBranch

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
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

theorem parsed_canonical {input x : FieldElement}
    (decoded : BlsFpFromBytes.reference input = some x) : ofLE x < modulus := by
  by_cases bounded : BlsFpFromBytes.inputValue input < modulus
  · have field := Option.some.inj ((BlsFpFromBytes.reference_valid input bounded).symm.trans decoded)
    rw [← field, ofLE_toLE, Nat.mod_eq_of_lt, BlsFpMul.referenceValue]
    · exact Nat.mod_lt _ (by decide +kernel)
    · exact (Nat.mod_lt _ (by decide +kernel : modulus > 0)).trans (by decide +kernel)
  · have invalid := BlsFpFromBytes.reference_invalid input (Nat.not_lt.mp bounded)
    rw [decoded] at invalid
    cases invalid

theorem ProductOutcome.context {base : Address} {c : Invocation base} {s t : State} {events}
    {site : ProductSite} (r : ProductOutcome site base c.cpu s t) (ctx : Context base c.cpu s)
    (run : LinkedExecution (imageAt base) s events t) : Context base c.cpu t := by
  have kept (p : Address) (away : ¬(ARM64.frame c.cpu).Contains p) :=
    r.frame p (fun h => away (local_inside c 1104 32 (by decide) h))
      (fun h => away (site.destination_inside c h))
  exact ctx.advance run (fun p h => kept p (fun inFrame => c.separated p (.inr inFrame) (.inl h)))
    (fun p ⟨kind, h⟩ => kept p (fun inFrame => c.separated p (.inr inFrame) (.inr (.inr ⟨kind, h⟩))))

theorem ProductOutcome.keep_x {base : Address} (c : Invocation base) {site : ProductSite} {s t : State}
    (r : ProductOutcome site base c.cpu s t) : readWords t.mem (xArea c.cpu).base = readWords s.mem (xArea c.cpu).base := by
  apply words_of_same_cells (xArea c.cpu) (local_valid c 1136 48 (by decide)) (Nat.le_refl 48)
  intro p held
  exact r.frame p
    (fun spill => local_disjoint c 1104 32 1136 48 (by decide) (by decide) p ⟨spill, held⟩)
    (fun result => site.destination_right_disjoint c p ⟨result, held⟩)

def cubeBytes (x : FieldElement) : FieldElement :=
  BlsFpMul.referenceBytes (BlsFpMul.referenceBytes x x) x

structure ThroughCube (base : Address) (origin out : State) (x : FieldElement) : Prop where
  cursor : Cursor base origin out CallSite.add.start
  context : Context base origin out
  xBytes : (readWords out.mem (xArea origin).base).bytes = x
  cube : (readWords out.mem (yArea origin).base).bytes = cubeBytes x
  saved : ∀ p, (saveArea origin).Contains p → out.mem.cells p = (frameMem origin 96#64).cells p
  frame : ∀ p, ¬(frame origin).Contains p → out.mem.cells p = origin.mem.cells p

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem through_cube {base : Address} (c : Invocation base) {x : FieldElement}
    (compressed : (wireHeader c.cpu).getLsbD 7 = true) (finite : (wireHeader c.cpu).getLsbD 6 = false)
    (valid : BlsFpFromBytes.reference (clearedEncoding c.cpu) = some x) :
    ∃ out events, LinkedExecution (imageAt base) c.cpu events out ∧ ThroughCube base c.cpu out x := by
  obtain ⟨parsed, _, parseRun, p⟩ := through_parse c compressed finite
  have success : parsed.readReg64 .x0 = 0#64 := by
    rw [p.status, BlsFpFromBytes.status, valid]
    rfl
  let s := execute StatusSite.parse.branch parsed
  have test := test_status .parse p.cursor p.context
  have step : Cursor base c.cpu s ProductSite.square.call.start := by
    have pc := test.2.1
    rw [success] at pc
    exact pc
  have context := p.context.advance test.1
    (fun a _ => congrArg (fun m : Arm64.Memory => m.cells a) test.2.2)
    (fun a _ => congrArg (fun m : Arm64.Memory => m.cells a) test.2.2)
  have xStart : (readWords s.mem (xArea c.cpu).base).bytes = x := by
    change (readWords (execute StatusSite.parse.branch parsed).mem (xArea c.cpu).base).bytes = x
    rw [test.2.2]
    exact p.value x valid
  have canonical : (readWords s.mem (xArea c.cpu).base).value < modulus := by
    rw [← ofLE_words, xStart]
    exact parsed_canonical valid
  obtain ⟨sq, _, squareRun, square⟩ := product_call .square c step context canonical
  have ctxSq := square.context context squareRun
  have xSq := square.keep_x c
  obtain ⟨out, _, cubeRun, cube⟩ := product_call .cube c square.cursor ctxSq (xSq.symm ▸ canonical)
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
  refine ⟨out, _, ((parseRun.append test.1).append squareRun).append cubeRun,
    ⟨cube.cursor, cube.context ctxSq cubeRun, ?_, ?_, ?_, ?_⟩⟩
  · rw [xOut, xSq, xStart]
  · change (readWords out.mem (ProductSite.cube.destination c.cpu).base).bytes = _
    rw [cube.output, xSq, xStart]
    change BlsFpMul.referenceBytes (readWords sq.mem (ProductSite.square.destination c.cpu).base).bytes x = cubeBytes x
    rw [square.output]
    change BlsFpMul.referenceBytes (BlsFpMul.referenceBytes (readWords s.mem (xArea c.cpu).base).bytes
      (readWords s.mem (xArea c.cpu).base).bytes) x = _
    rw [xStart]
    rfl
  · intro address held
    exact (keepProduct .cube cube held).trans ((keepProduct .square square held).trans
      ((congrArg (fun m : Arm64.Memory => m.cells address) test.2.2).trans (p.saved address held)))
  · intro address outside
    exact (keepFrame .cube cube outside).trans ((keepFrame .square square outside).trans
      ((congrArg (fun m : Arm64.Memory => m.cells address) test.2.2).trans (p.frame address outside)))

end Crypto.BlsG1Uncompress.ARM64
