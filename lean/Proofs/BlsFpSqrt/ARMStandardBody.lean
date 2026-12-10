import Proofs.BlsFpSqrt.ARMStandardDecision

namespace Crypto.BlsFpSqrt.ARM64.Standard

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpSqrt.ARM64 (ReadPairs squareMatches chosen)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Mul (read_field_agree)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlices_disjoint)

theorem square_inside {base : Address} (c : Invocation base) {p : Address}
    (hit : (squareArea c.cpu).Contains p) : (frame c.cpu).Contains p :=
  (stack_subset c 992 48 (by decide)).2 _ hit

theorem spill_inside {base : Address} (c : Invocation base) {p : Address}
    (hit : (squareSpill c.cpu).Contains p) : (frame c.cpu).Contains p :=
  (stack_subset c 912 32 (by decide)).2 _ hit

private theorem square_before_output {base : Address} (c : Invocation base) {s out : State}
    (pow : Powered c s) (sq : Squared c s out) (p : Address) (away : ¬(frame c.cpu).Contains p) :
    out.mem.cells p = c.cpu.mem.cells p :=
  (sq.frame p (fun hit => away (spill_inside c hit)) (fun hit => away (square_inside c hit))).trans
    ((pow.frame p (fun hit => away (child_inside c hit)) (fun hit => away (candidate_inside c hit))).trans
      (frame_outside c p (fun hit => away (saved_inside c hit))))

private theorem candidate_stays {base : Address} (c : Invocation base) {s out : State}
    (pow : Powered c s) (sq : Squared c s out) :
    (readWords out.mem (candidateArea c.cpu).base).value = candidateValue c.cpu := by
  have cv := (stack_subset c 944 48 (by decide)).1
  have words : readWords out.mem (candidateArea c.cpu).base = readWords s.mem (candidateArea c.cpu).base := by
    apply read_field_agree _ cv
    intro p inside
    apply sq.frame p
    · have sep := regionSlices_disjoint (frame c.cpu) 912 32 944 48 c.stackValid
        (by decide) (by change 992 ≤ stackBytes; decide)
      exact fun hit => sep p ⟨hit, inside⟩
    · have sep := regionSlices_disjoint (frame c.cpu) 944 48 992 48 c.stackValid
        (by decide) (by change 1040 ≤ stackBytes; decide)
      exact fun hit => sep p ⟨inside, hit⟩
  rw [words]
  exact pow.value

private theorem compare_input {base : Address} (c : Invocation base) {s out : State}
    (pow : Powered c s) (sq : Squared c s out) :
    (readWords out.mem (out.readReg64 .x20)).value = inputValue c.cpu := by
  rw [sq.retainedInput]
  unfold inputValue
  congr 1
  apply read_field_agree _ c.inputValid
  exact fun p inside => square_before_output c pow sq p (fun hit => c.stackInput p ⟨hit, inside⟩)

private theorem compare_square {base : Address} (c : Invocation base) {s out : State} (sq : Squared c s out) :
    (readWords out.mem (out.sp + 48#64)).value = squareValue c.cpu := by
  rw [sq.stack, ← show (squareArea c.cpu).base = candidateAt c.cpu + 48#64 from square_base _]
  exact sq.result

private theorem compared_ok {base : Address} (c : Invocation base) {s out : State}
    (pow : Powered c s) (sq : Squared c s out) :
    squareMatches out ↔ (reference (inputValue c.cpu)).isSome = true := by
  unfold squareMatches
  rw [compare_square c sq, compare_input c pow sq]
  have answer : reference (inputValue c.cpu) =
      if squareValue c.cpu = inputValue c.cpu then some (candidateValue c.cpu) else none :=
    reference_of_candidate _ c.inputReduced
  rw [answer]
  by_cases equal : squareValue c.cpu = inputValue c.cpu <;> simp [equal]

theorem aligned_for_compare {base : Address} (c : Invocation base) {s out : State}
    (sq : Squared c s out) : out.spAligned = true := by
  change ((out.sp &&& 15#64) == 0#64) = true
  rw [sq.stack]
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  change (candidateAt c.cpu).toNat &&& (2 ^ 4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact aligned_candidate c

private theorem read_pairs {base : Address} (c : Invocation base) {s : State}
    {events : List InstructionObservation} (walk : LinkedExecution (imageAt base) c.cpu events s)
    (r : Region) (valid : r.Valid) (width : r.bytes = 48)
    (read : ∀ p, r.Contains p → c.cpu.mem.canRead p 1 = true) : ReadPairs s.mem r.base 3 := by
  intro i within
  constructor
  · exact keep_readable walk _ _ (caller_region_read _ _ valid read _ _ (by rw [width]; omega))
  · rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
    exact keep_readable walk _ _ (caller_region_read _ _ valid read _ _ (by rw [width]; omega))


structure BodyResult {base : Address} (c : Invocation base) (s : State) : Prop where
  pc : s.pc = base + (if accepted c.cpu then 164#64 else 232#64)
  stack : s.sp = candidateAt c.cpu
  destination : s.readReg64 .x19 = (outputArea c.cpu).base
  value : (readWords s.mem (candidateArea c.cpu).base).value = candidateValue c.cpu
  unchanged : ∀ p, ¬(frame c.cpu).Contains p → s.mem.cells p = c.cpu.mem.cells p
  saved : ∀ p, (savedArea c.cpu).Contains p →
    s.mem.cells p = (Crypto.HMACSHA256.ARM64.frameMem c.cpu 96#64).cells p
  live : s.status = .Running

theorem scan_grants {base : Address} (c : Invocation base) {p s : State}
    (squared : Squared c p s) {early : List InstructionObservation}
    (ready : LinkedExecution (imageAt base) c.cpu early s) :
    ReadPairs s.mem (s.sp + 48#64) 3 ∧ ReadPairs s.mem (s.readReg64 .x20) 3 := by
  have left : ReadPairs s.mem (s.sp + 48#64) 3 := by
    rw [squared.stack, ← show (squareArea c.cpu).base = candidateAt c.cpu + 48#64 from square_base _]
    exact read_pairs c ready (squareArea c.cpu) (stack_subset c 992 48 (by decide)).1 rfl
      (fun p hit => c.readStack p (square_inside c hit))
  have right : ReadPairs s.mem (s.readReg64 .x20) 3 := by
    rw [squared.retainedInput]
    exact read_pairs c ready (inputArea c.cpu) c.inputValid rfl c.readInput
  exact ⟨left, right⟩

set_option maxRecDepth 12000 in
theorem body_after_square {base : Address} (c : Invocation base) {p s : State}
    (powered : Powered c p) (squared : Squared c p s) {early : List InstructionObservation}
    (ready : LinkedExecution (imageAt base) c.cpu early s) :
    ∃ last, LinkedExecution (imageAt base) s last (chosen s) ∧ BodyResult c (chosen s) ∧
      DecisionTrace (base := base) s last := by
  obtain ⟨left, right⟩ := scan_grants c squared ready
  obtain ⟨last, decided, test, observations⟩ := decision_detailed squared.pc (ready.keeps_code (c.loaded .sqrt))
    (aligned_for_compare c squared) squared.live left right
  have branch : (chosen s).pc = base + (if accepted c.cpu then 164#64 else 232#64) := by
    rw [test.pc, squared.pc]
    have same := compared_ok c powered squared
    have h : squareMatches s ↔ accepted c.cpu = true := same
    by_cases ok : squareMatches s
    · have choice := h.mp ok
      simp [ok, choice, BitVec.add_assoc]
    · have choice : accepted c.cpu = false := Bool.eq_false_iff.mpr (fun success => ok (h.mpr success))
      simp [ok, choice, BitVec.add_assoc]
  refine ⟨last, decided, ⟨branch, test.stack.trans squared.stack,
    test.destination.trans squared.destination, ?_, ?_, ?_, test.live.trans squared.live⟩, observations⟩
  · rw [test.memory]
    exact candidate_stays c powered squared
  · intro p away
    rw [test.memory]
    exact square_before_output c powered squared p away
  · intro p saved
    have pFrame := regionSlices_disjoint (frame c.cpu) 0 944 1040 96 c.stackValid
      (by decide) (by change 1136 ≤ stackBytes; decide)
    have pOutput := regionSlices_disjoint (frame c.cpu) 944 48 1040 96 c.stackValid
      (by decide) (by change 1136 ≤ stackBytes; decide)
    have sSpill := regionSlices_disjoint (frame c.cpu) 912 32 1040 96 c.stackValid
      (by decide) (by change 1136 ≤ stackBytes; decide)
    have sOutput := regionSlices_disjoint (frame c.cpu) 992 48 1040 96 c.stackValid
      (by decide) (by change 1136 ≤ stackBytes; decide)
    rw [test.memory]
    exact (squared.frame p (fun hit => sSpill p ⟨hit, saved⟩)
      (fun hit => sOutput p ⟨hit, saved⟩)).trans
      ((powered.frame p (fun hit => pFrame p ⟨hit, saved⟩)
        (fun hit => pOutput p ⟨hit, saved⟩)).trans
        (congrArg (·.cells p) (power_entry c.cpu c.pc).memory))

theorem body {base : Address} (c : Invocation base) :
    ∃ out events, LinkedExecution (imageAt base) c.cpu events out ∧ BodyResult c out := by
  obtain ⟨first, entered⟩ := power_entry_path c
  obtain ⟨p, pe, power, powered⟩ := power_completed c entered
  have front := entered.append power
  obtain ⟨s, se, square, squared⟩ := square_completed c powered front
  have ready := front.append square
  obtain ⟨last, tested, result, _⟩ := body_after_square c powered squared ready
  exact ⟨chosen s, _, ready.append tested, result⟩

end Crypto.BlsFpSqrt.ARM64.Standard
