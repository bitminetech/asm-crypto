import Proofs.BlsFp12MulStandard.Memory
import Proofs.BlsFp12Mul.Values

namespace Crypto.BlsFp12MulStandard

open Crypto.BlsFp12Mul (element values fromFp12 decoded_values validated_output recovered_value)
open Crypto.BlsFp6Neg (readFp6)
open Crypto.BlsFp6Mul (toFp6)
open EthLib.Cryptography.Bls (Fp6)

def coefficients (l : Layout) (m : Arm64.Memory) (g : Group) (i : Fin 2) :=
  readFp6 m (l.address g i)

def slots (l : Layout) (m : Arm64.Memory) : Slots :=
  ⟨⟨toFp6 (coefficients l m .input 0).bytes, toFp6 (coefficients l m .input 1).bytes⟩,
    ⟨toFp6 (coefficients l m .other 0).bytes, toFp6 (coefficients l m .other 1).bytes⟩,
    fun i => toFp6 (coefficients l m .scratch i).bytes,
    fun i => toFp6 (coefficients l m .sums i).bytes,
    fun i => toFp6 (coefficients l m .result i).bytes⟩

private theorem slots_input (l : Layout) (m : Arm64.Memory) :
    (slots l m).input = Crypto.BlsFp12Mul.toFp12 (element m (l.base .input)) := by
  unfold slots coefficients Layout.address Crypto.BlsFp12Mul.toFp12 element
  simp only [show BitVec.ofNat 64 (288 * (0 : Fin 2).val) = 0#64 from rfl,
    BitVec.add_zero]
  rfl

private theorem slots_other (l : Layout) (m : Arm64.Memory) :
    (slots l m).other = Crypto.BlsFp12Mul.toFp12 (element m (l.base .other)) := by
  unfold slots coefficients Layout.address Crypto.BlsFp12Mul.toFp12 element
  simp only [show BitVec.ofNat 64 (288 * (0 : Fin 2).val) = 0#64 from rfl,
    BitVec.add_zero]
  rfl

private theorem slots_read (l : Layout) (m : Arm64.Memory) (a : Operand) :
    (slots l m).read a = read l m a := by
  cases a with
  | input i | other i => fin_cases i <;> rfl
  | scratch i | sums i | result i => rfl

private theorem Step.written {l : Layout} {site : Site} {m n : Arm64.Memory}
    (step : Step l site m n) :
    toFp6 (coefficients l n site.destination.group site.destination.index).bytes =
      site.operation.evaluate (slots l m).read := by
  have same : (slots l m).read = read l m := funext (slots_read l m)
  rw [same]
  have output := step.output
  exact recovered_value _ (validated_output _ _ output) _ output

private theorem Step.update {l : Layout} (v : l.Valid) {site : Site} {m n : Arm64.Memory}
    (step : Step l site m n) (g : Group) (i : Fin 2) :
    toFp6 (coefficients l n g i).bytes =
      if site.destination.group = g ∧ site.destination.index = i then
        site.operation.evaluate (slots l m).read else toFp6 (coefficients l m g i).bytes := by
  by_cases group : site.destination.group = g
  · by_cases index : site.destination.index = i
    · simpa only [group, index, and_self, if_pos rfl] using step.written
    · rw [if_neg (fun e => index e.2)]
      unfold coefficients
      rw [step.keeps v (.inr index)]
  · rw [if_neg (fun e => group e.1)]
    unfold coefficients
    rw [step.keeps v (.inl group)]

private theorem Step.updates_slots {l : Layout} (v : l.Valid) {site : Site} {m n : Arm64.Memory}
    (step : Step l site m n) : slots l n = site.apply (slots l m) := by
  rcases site with ⟨dest, op⟩
  cases dest with
  | scratch j =>
    have in0 := step.update v .input 0
    have in1 := step.update v .input 1
    have b0 := step.update v .other 0
    have b1 := step.update v .other 1
    have sums := funext (step.update v .sums)
    have work := funext (step.update v .scratch)
    have result := funext (step.update v .result)
    simp [Destination.group, Destination.index] at in0 in1 b0 b1 work sums result
    unfold slots Site.apply
    rw [in0, in1, b0, b1, work, sums, result]
    rfl
  | sums j =>
    have in0 := step.update v .input 0
    have in1 := step.update v .input 1
    have b0 := step.update v .other 0
    have b1 := step.update v .other 1
    have sums := funext (step.update v .sums)
    have work := funext (step.update v .scratch)
    have result := funext (step.update v .result)
    simp [Destination.group, Destination.index] at in0 in1 b0 b1 work sums result
    unfold slots Site.apply
    rw [in0, in1, b0, b1, work, sums, result]
    rfl
  | result j =>
    have in0 := step.update v .input 0
    have in1 := step.update v .input 1
    have b0 := step.update v .other 0
    have b1 := step.update v .other 1
    have sums := funext (step.update v .sums)
    have work := funext (step.update v .scratch)
    have result := funext (step.update v .result)
    simp [Destination.group, Destination.index] at in0 in1 b0 b1 work sums result
    unfold slots Site.apply
    rw [in0, in1, b0, b1, work, sums, result]
    rfl

theorem Flow.folds_slots {l : Layout} (v : l.Valid) {sites : List Site} {m n : Arm64.Memory}
    (trace : Flow l sites m n) : slots l n = sites.foldl (fun s site => site.apply s) (slots l m) := by
  induction trace with
  | nil => rfl
  | step head _ tail => rw [List.foldl_cons, ← head.updates_slots v, tail]

theorem Flow.decoded_result {l : Layout} (v : l.Valid) {m n : Arm64.Memory}
    {rv : Bool} (trace : Flow l (planFor rv) m n) :
    (slots l n).output = (Crypto.BlsFp12Mul.toFp12 (element m (l.base .input))) *
      Crypto.BlsFp12Mul.toFp12 (element m (l.base .other)) := by
  rw [trace.folds_slots v, plan_reference, slots_input, slots_other]

theorem Step.canonical {l : Layout} {site : Site} {m n : Arm64.Memory} (run : Step l site m n) :
    (coefficients l n site.destination.group site.destination.index).canonical :=
  validated_output _ _ run.output

theorem Step.preserves_canonical {l : Layout} (v : l.Valid) {site : Site} {m n : Arm64.Memory}
    (run : Step l site m n) {g : Group} {i : Fin 2}
    (initial : (coefficients l m g i).canonical) : (coefficients l n g i).canonical := by
  by_cases group : site.destination.group = g
  · by_cases index : site.destination.index = i
    · simpa only [group, index] using run.canonical
    · unfold coefficients at *
      simpa only [run.keeps v (.inr index)] using initial
  · unfold coefficients at *
    simpa only [run.keeps v (.inl group)] using initial

theorem Flow.preserves_canonical {l : Layout} (v : l.Valid) {sites : List Site} {m n : Arm64.Memory}
    (run : Flow l sites m n) {g : Group} {i : Fin 2}
    (initial : (coefficients l m g i).canonical) : (coefficients l n g i).canonical := by
  induction run with
  | nil => exact initial
  | step next rest ih => exact ih (next.preserves_canonical v initial)

theorem Flow.canonical_after_write {l : Layout} (v : l.Valid) {sites : List Site} {m n : Arm64.Memory}
    (run : Flow l sites m n) {g : Group} {i : Fin 2}
    (written : ∃ site ∈ sites, site.destination.group = g ∧ site.destination.index = i) :
    (coefficients l n g i).canonical := by
  induction run with
  | nil => simp at written
  | step first rest ih =>
    obtain ⟨site, present, group, index⟩ := written
    rcases List.mem_cons.mp present with rfl | later
    · have start := first.canonical
      rw [group, index] at start
      exact rest.preserves_canonical v start
    · exact ih ⟨site, later, group, index⟩

theorem Flow.output {l : Layout} (v : l.Valid) {m n : Arm64.Memory}
    {rv : Bool} (trace : Flow l (planFor rv) m n) :
    values n (l.base .result) = reference (element m (l.base .input)) (element m (l.base .other)) := by
  have low := trace.canonical_after_write v (g := .result) (i := 0)
    ⟨⟨.result 0, .add (.scratch 0) (.sums 1)⟩, by cases rv <;> decide, rfl, rfl⟩
  have high := trace.canonical_after_write v (g := .result) (i := 1)
    ⟨⟨.result 1, .subtract (.sums 1) (.scratch 1)⟩, by cases rv <;> decide, rfl, rfl⟩
  have actual := congrArg fromFp12 (trace.decoded_result v)
  change (Crypto.BlsFp6Mul.fromFp6 (toFp6 (coefficients l n .result 0).bytes),
    Crypto.BlsFp6Mul.fromFp6 (toFp6 (coefficients l n .result 1).bytes)) =
    reference (element m (l.base .input)) (element m (l.base .other)) at actual
  rw [decoded_values _ low, decoded_values _ high] at actual
  unfold coefficients Layout.address at actual
  simpa only [show BitVec.ofNat 64 (288 * (0 : Fin 2).val) = 0#64 from rfl, BitVec.add_zero]
    using actual

structure CanonicalMemory (l : Layout) (m : Arm64.Memory) (written : List Destination) : Prop where
  input : ∀ i, (coefficients l m .input i).canonical
  other : ∀ i, (coefficients l m .other i).canonical
  saved : ∀ d ∈ written, (coefficients l m d.group d.index).canonical

theorem CanonicalMemory.ready {l : Layout} {m : Arm64.Memory} {written : List Destination}
    (h : CanonicalMemory l m written) (a : Operand) (initialized : a.initialized written = true) :
    (coefficients l m a.group a.index).canonical := by
  cases a with
  | input i => exact h.input i
  | other i => exact h.other i
  | scratch i => exact h.saved (.scratch i) (List.contains_iff_mem.mp initialized)
  | sums i => exact h.saved (.sums i) (List.contains_iff_mem.mp initialized)
  | result i => exact h.saved (.result i) (List.contains_iff_mem.mp initialized)

theorem CanonicalMemory.advance {l : Layout} (v : l.Valid) {m n : Arm64.Memory}
    {site : Site} {written : List Destination} (h : CanonicalMemory l m written) (step : Step l site m n) :
    CanonicalMemory l n (site.writes written) := by
  refine ⟨fun i => step.preserves_canonical v (h.input i),
    fun i => step.preserves_canonical v (h.other i), fun i held => ?_⟩
  rcases List.mem_cons.mp held with rfl | old
  · exact step.canonical
  · exact step.preserves_canonical v (h.saved i old)

end Crypto.BlsFp12MulStandard
