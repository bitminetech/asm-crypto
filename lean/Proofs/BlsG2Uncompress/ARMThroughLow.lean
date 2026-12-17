import Proofs.BlsG2Uncompress.ARMThroughParse
import Proofs.BlsG2Uncompress.ARMStatusBranch

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.ChaCha20.ARM64 (execute)

def lowEncoding (s : State) := lowBytes (inputBytes s)

structure ThroughLow (base : Address) (origin out : State) : Prop where
  cursor : Cursor base origin out 0x194
  context : Context base origin out
  status : out.readReg64 .x0 = Crypto.BlsFpFromBytes.status (lowEncoding origin)
  value : ∀ hi lo, Crypto.BlsFpFromBytes.reference (clearedEncoding origin) = some hi →
    Crypto.BlsFpFromBytes.reference (lowEncoding origin) = some lo →
    (Crypto.BlsFp6Neg.readFp2 out.mem (xArea origin).base).bytes = ⟨lo, hi⟩
  saved : ∀ p, (saveArea origin).Contains p → out.mem.cells p = (frameMem origin 96#64).cells p
  frame : ∀ p, ¬(frame origin).Contains p → out.mem.cells p = origin.mem.cells p

def highAccepted (s : State) := execute StatusSite.parseHigh.branch s

theorem accept_high {base : Address} {origin s : State}
    (h : ThroughParse base origin s) {hi : FieldElement}
    (ok : BlsFpFromBytes.reference (clearedEncoding origin) = some hi) :
    LinkedExecution (imageAt base) s [statusObservation .parseHigh base (workingStack origin) 0#64] (highAccepted s) ∧
    Cursor base origin (highAccepted s) (parseSite false).start ∧
    Context base origin (highAccepted s) ∧ (highAccepted s).mem = s.mem := by
  have status : s.readReg64 .x0 = 0#64 := by rw [h.status, BlsFpFromBytes.status, ok]; rfl
  obtain ⟨test, cursor, keep⟩ := test_status .parseHigh h.cursor h.context
  have ctx := h.context.advance test
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) keep)
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) keep)
  rw [status_observation .parseHigh h.cursor h.context, status] at test
  rw [status] at cursor
  exact ⟨test, cursor, ctx, keep⟩

theorem low_result {base : Address} (c : Invocation base) {s t : State} (h : ThroughParse base c.cpu s)
    (mem : (highAccepted s).mem = s.mem) (ctx : Context base c.cpu (highAccepted s))
    {trace : List InstructionObservation} (path : LinkedExecution (imageAt base) (highAccepted s) trace t)
    (res : ParserOutcome false base c.cpu (highAccepted s) t) : ThroughLow base c.cpu t := by
  have before : parserInput false c.cpu (highAccepted s) = lowEncoding c.cpu := by
    rw [parserInput, mem]
    exact h.low
  have outside (p : Address) (away : ¬(frame c.cpu).Contains p) :
      t.mem.cells p = (highAccepted s).mem.cells p :=
    res.frame p (fun hit => away (local_inside c 1152 176 (by decide) hit))
      (fun hit => away (local_inside c 1328 48 (by decide) hit))
  have after := ctx.advance path
    (fun p held => outside p (fun hit => c.separated p (.inr hit) (.inl held)))
    (fun p ⟨kind, held⟩ => outside p (fun hit => c.separated p (.inr hit) (.inr (.inr ⟨kind, held⟩))))
  refine ⟨res.cursor, after, res.status.trans (congrArg BlsFpFromBytes.status before), ?_, ?_, ?_⟩
  · intro hi lo high low
    have kept : readWords t.mem (parseResult true c.cpu).base = readWords s.mem (parseResult true c.cpu).base := by
      apply words_of_same_cells _ (local_valid c 1376 48 (by decide)) (Nat.le_refl 48)
      intro p held
      rw [res.frame p (fun hit => local_disjoint c 1152 176 1376 48 (by decide) (by decide) p ⟨hit, held⟩)
        (fun hit => local_disjoint c 1328 48 1376 48 (by decide) (by decide) p ⟨hit, held⟩), mem]
    have pos : (xArea c.cpu).base + 48#64 = (parseResult true c.cpu).base := by
      rw [x_base, parse_result_base]; rfl
    change Crypto.BlsFp2Add.Element.mk (readWords t.mem (xArea c.cpu).base).bytes
      (readWords t.mem ((xArea c.cpu).base + 48#64)).bytes = _
    rw [pos, kept, h.value hi high]
    exact congrArg (fun x => Crypto.BlsFp2Add.Element.mk x hi) (res.value lo (before.symm ▸ low))
  · intro p held
    rw [res.frame p (fun hit => local_disjoint c 1152 176 1728 96 (by decide) (by decide) p ⟨hit, held⟩)
      (fun hit => local_disjoint c 1328 48 1728 96 (by decide) (by decide) p ⟨hit, held⟩), mem]
    exact h.saved p held
  · intro p away
    rw [outside p away, mem]
    exact h.frame p away

theorem paired_through_low {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (compressed : (wireHeader a.cpu).getLsbD 7 = true) (finite : (wireHeader a.cpu).getLsbD 6 = false)
    {hi : FieldElement} (ok : BlsFpFromBytes.reference (clearedEncoding a.cpu) = some hi) :
    ∃ outA outB events, events.length ≤ 37 + 2 * BlsFpFromBytes.StandardARM64.stepBound ∧
      LinkedExecution (imageAt base) a.cpu events outA ∧ LinkedExecution (imageAt base) b.cpu events outB ∧
      ThroughLow base a.cpu outA ∧ ThroughLow base b.cpu outB := by
  obtain ⟨s, t, front, n, pa, pb, ha, hb⟩ := paired_through_parse a b same compressed finite
  have okB : BlsFpFromBytes.reference (clearedEncoding b.cpu) = some hi := by
    simpa only [clearedEncoding, same.encoding] using ok
  obtain ⟨xa, ca, ua, ma⟩ := accept_high ha ok
  obtain ⟨xb, cb, ub, mb⟩ := accept_high hb okB
  have stack : workingStack a.cpu = workingStack b.cpu := congrArg (· - 496#64) same.stack
  rw [← stack] at xb
  have inputs : parserInput false a.cpu (highAccepted s) = parserInput false b.cpu (highAccepted t) := by
    have la := ha.low
    have lb := hb.low
    unfold parserInput at la lb ⊢
    rw [ma, mb, la, lb, same.encoding]
  obtain ⟨sa, sb, back, m, ya, yb, ra, rb⟩ :=
    paired_parse_effect false a b ca cb ua ub same.stack inputs
  refine ⟨sa, sb, _, ?_, (pa.append xa).append ya, (pb.append xb).append yb,
    low_result a ha ma ua ya ra, low_result b hb mb ub yb rb⟩
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

#print axioms accept_high
#print axioms low_result
#print axioms paired_through_low

end Crypto.BlsG2Uncompress.ARM64
