import Proofs.BlsFp12Square.Memory

namespace Crypto.BlsFp12Square

open Crypto.BlsFp12Mul (coefficientAt coefficient_valid coefficient_inside element values
  fp6_bytes_agree recovered_value validated_output decoded_values toFp12 fromFp12)
open Crypto.BlsFp6Neg (Coefficients fullRegion readFp6)
open Crypto.BlsFp6Mul (toFp6 fromFp6)
open EthLib.Cryptography.Bls (Fp6 Fp12)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def slots (l : Layout) (m : Arm64.Memory) : Slots :=
  ⟨toFp12 (element m l.input), fun i => read l m (.scratch i),
    fun i => toFp6 (readFp6 m (coefficientAt l.result i)).bytes⟩

theorem slots_read (l : Layout) (m : Arm64.Memory) (a : Operand) :
    (slots l m).read a = read l m a := by
  cases a with
  | input i =>
    fin_cases i
    · change toFp6 (readFp6 m l.input).bytes = toFp6 (readFp6 m (l.input + 0#64)).bytes
      rw [BitVec.add_zero]
    · rfl
  | scratch i => rfl

private theorem Step.keeps_region {l : Layout} {site : Site} {m n : Arm64.Memory}
    (h : Step l site m n) {address : Crypto.X25519.Add.Word}
    (fit : (fullRegion address).Valid)
    (apartChild : (fullRegion address).Disjoint l.child)
    (apartDestination : (fullRegion address).Disjoint (fullRegion (site.destination.address l))) :
    readFp6 n address = readFp6 m address :=
  fp6_bytes_agree n m fit (fun p inside => h.frame p
    (fun child => apartChild p ⟨inside, child⟩) (fun out => apartDestination p ⟨inside, out⟩))

theorem Step.scratch_input {l : Layout} {m n : Arm64.Memory} {i : Fin 3} {op : Operation}
    (v : l.Valid) (h : Step l ⟨.scratch i, op⟩ m n) (j : Fin 2) :
    readFp6 n (coefficientAt l.input j) = readFp6 m (coefficientAt l.input j) :=
  h.keeps_region (coefficient_valid v.input j)
    (fun p hit => v.childInput p ⟨hit.2, coefficient_inside v.input j p hit.1⟩)
    (fun p hit => v.workInput p ⟨work_inside v i p hit.2, coefficient_inside v.input j p hit.1⟩)

private theorem Step.scratch_result {l : Layout} {m n : Arm64.Memory} {i : Fin 3} {op : Operation}
    (v : l.Valid) (h : Step l ⟨.scratch i, op⟩ m n) (j : Fin 2) :
    readFp6 n (coefficientAt l.result j) = readFp6 m (coefficientAt l.result j) :=
  h.keeps_region (coefficient_valid v.result j)
    (fun p hit => v.childOut p ⟨hit.2, coefficient_inside v.result j p hit.1⟩)
    (fun p hit => v.workOut p ⟨work_inside v i p hit.2, coefficient_inside v.result j p hit.1⟩)

theorem Step.scratch_other {l : Layout} {m n : Arm64.Memory} {i j : Fin 3} {op : Operation}
    (v : l.Valid) (h : Step l ⟨.scratch i, op⟩ m n) (apart : j ≠ i) :
    readFp6 n (workAt l j) = readFp6 m (workAt l j) :=
  h.keeps_region (work_valid v j)
    (fun p hit => v.childWork p ⟨hit.2, work_inside v j p hit.1⟩)
    (work_disjoint v j i apart)

theorem Step.result_work {l : Layout} {m n : Arm64.Memory} {i : Fin 2} {op : Operation}
    (v : l.Valid) (h : Step l ⟨.result i, op⟩ m n) (j : Fin 3) :
    readFp6 n (workAt l j) = readFp6 m (workAt l j) :=
  h.keeps_region (work_valid v j)
    (fun p hit => v.childWork p ⟨hit.2, work_inside v j p hit.1⟩)
    (fun p hit => v.workOut p ⟨work_inside v j p hit.1, coefficient_inside v.result i p hit.2⟩)

private theorem Step.result_other {l : Layout} {m n : Arm64.Memory} {i j : Fin 2} {op : Operation}
    (v : l.Valid) (h : Step l ⟨.result i, op⟩ m n) (apart : j ≠ i) :
    readFp6 n (coefficientAt l.result j) = readFp6 m (coefficientAt l.result j) :=
  h.keeps_region (coefficient_valid v.result j)
    (fun p hit => v.childOut p ⟨hit.2, coefficient_inside v.result j p hit.1⟩)
    (coefficients_disjoint v.result j i apart)

private theorem step_value {l : Layout} {site : Site} {m n : Arm64.Memory} (h : Step l site m n) :
    toFp6 (readFp6 n (site.destination.address l)).bytes =
      site.operation.evaluate (slots l m).read := by
  have eq : site.operation.evaluate (slots l m).read = site.operation.evaluate (read l m) := by
    cases site.operation <;> simp only [Operation.evaluate, slots_read]
  rw [eq]
  exact recovered_value _ (validated_output _ _ h.value) _ h.value

private theorem scratch_update {l : Layout} {m n : Arm64.Memory} {i : Fin 3} {op : Operation}
    (v : l.Valid) (h : Step l ⟨.scratch i, op⟩ m n) :
    slots l n = (Site.mk (.scratch i) op).apply (slots l m) := by
  have first : readFp6 n l.input = readFp6 m l.input := by
    have same := h.scratch_input v 0
    change readFp6 n (l.input + 0#64) = readFp6 m (l.input + 0#64) at same
    simpa only [BitVec.add_zero] using same
  have second : readFp6 n (l.input + 288#64) = readFp6 m (l.input + 288#64) :=
    h.scratch_input v 1
  have work : (fun j => read l n (.scratch j)) =
      fun j => if i = j then op.evaluate (slots l m).read else read l m (.scratch j) := by
    funext j
    by_cases eq : i = j
    · subst j
      simpa only [if_pos rfl] using step_value h
    · rw [if_neg eq]
      exact congrArg (toFp6 ∘ Coefficients.bytes) (h.scratch_other v (Ne.symm eq))
  have output : (fun j => toFp6 (readFp6 n (coefficientAt l.result j)).bytes) =
      fun j => toFp6 (readFp6 m (coefficientAt l.result j)).bytes := by
    funext j
    rw [h.scratch_result v j]
  unfold slots Site.apply element
  rw [first, second, work, output]
  rfl

def scratchPlan : List Site := plan.take 7

def resultLow : Site := ⟨.result 0, .subtract (.scratch 1) (.scratch 2)⟩
def resultHigh : Site := ⟨.result 1, .add (.scratch 0) (.scratch 0)⟩

theorem plan_split : plan = scratchPlan ++ [resultLow, resultHigh] := rfl

private theorem Flow.split {l : Layout} {a b : List Site} {m n : Arm64.Memory} (h : Flow l (a ++ b) m n) :
    ∃ k, Flow l a m k ∧ Flow l b k n := by
  induction a generalizing m with
  | nil => exact ⟨m, .nil _, h⟩
  | cons site tail ih =>
    cases h with
    | step front back =>
      obtain ⟨k, first, second⟩ := ih back
      exact ⟨k, .step front first, second⟩

private theorem Flow.scratch_slots {l : Layout} {sites : List Site} {m n : Arm64.Memory}
    (v : l.Valid) (h : Flow l sites m n) (scratchOnly : ∀ s ∈ sites, ∃ i, s.destination = .scratch i) :
    slots l n = sites.foldl (fun s site => site.apply s) (slots l m) := by
  induction h with
  | nil => rfl
  | @step site tail m n out front _ ih =>
    obtain ⟨i, scratch⟩ := scratchOnly site List.mem_cons_self
    obtain ⟨destination, op⟩ := site
    change destination = _ at scratch
    subst destination
    rw [List.foldl_cons, ← scratch_update v front]
    exact ih (fun x hx => scratchOnly x (List.mem_cons_of_mem _ hx))

private theorem scratch_only : ∀ s ∈ scratchPlan, ∃ i, s.destination = .scratch i := by
  intro s member
  simp only [scratchPlan, plan, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil,
    or_false] at member
  rcases member with h | h | h | h | h | h | h <;> subst s <;> exact ⟨_, rfl⟩

private theorem result_fold (l : Layout) (k : Arm64.Memory) :
    ([resultLow, resultHigh].foldl (fun s site => site.apply s) (slots l k)).output =
      ⟨read l k (.scratch 1) - read l k (.scratch 2),
        read l k (.scratch 0) + read l k (.scratch 0)⟩ := rfl

private theorem result_value {l : Layout} {k mid out : Arm64.Memory} (v : l.Valid)
    (low : Step l resultLow k mid) (high : Step l resultHigh mid out) :
    values out l.result =
      fromFp12 ⟨read l k (.scratch 1) - read l k (.scratch 2),
        read l k (.scratch 0) + read l k (.scratch 0)⟩ := by
  have lowAt : coefficientAt l.result 0 = l.result := by
    change l.result + 0#64 = l.result
    exact BitVec.add_zero _
  have highAt : coefficientAt l.result 1 = l.result + 288#64 := rfl
  have lowStep : Step l ⟨.result 0, .subtract (.scratch 1) (.scratch 2)⟩ k mid := low
  have highStep : Step l ⟨.result 1, .add (.scratch 0) (.scratch 0)⟩ mid out := high
  have saved := Step.result_other v highStep (by decide : (0 : Fin 2) ≠ 1)
  rw [lowAt] at saved
  have first := lowStep.value
  have second := highStep.value
  simp only [Destination.address, Operation.evaluate, lowAt] at first
  simp only [Destination.address, Operation.evaluate, highAt] at second
  have same := lowStep.result_work v 0
  have keep : read l mid (.scratch 0) = read l k (.scratch 0) :=
    congrArg (toFp6 ∘ Coefficients.bytes) same
  unfold values
  rw [saved, first, second, keep]
  rfl

private theorem Flow.result_value {l : Layout} {k out : Arm64.Memory} (v : l.Valid)
    (suffix : Flow l [resultLow, resultHigh] k out) :
    values out l.result =
      fromFp12 ⟨read l k (.scratch 1) - read l k (.scratch 2),
        read l k (.scratch 0) + read l k (.scratch 0)⟩ := by
  cases suffix with
  | step low rest =>
    cases rest with
    | step high done =>
      cases done
      exact Crypto.BlsFp12Square.result_value v low high

theorem Flow.value {l : Layout} {m n : Arm64.Memory} (v : l.Valid) (h : Flow l plan m n) :
    values n l.result = reference (element m l.input) := by
  rw [plan_split] at h
  obtain ⟨k, earlier, finish⟩ := h.split
  have atK := earlier.scratch_slots v scratch_only
  have ref := plan_reference (slots l m)
  rw [plan_split, List.foldl_append, ← atK, result_fold] at ref
  exact (finish.result_value v).trans (congrArg fromFp12 ref)

end Crypto.BlsFp12Square
