import Proofs.BlsFp12Mul.Memory
import Proofs.BlsFp12Mul.Values

namespace Crypto.BlsFp12Mul

open Crypto.BlsFp6Neg (fullRegion Coefficients readFp6)
open Crypto.BlsFp6Mul (toFp6 fromFp6)
open Crypto.X25519.Add (Word)
open EthLib.Cryptography.Bls (Fp6 Fp12)

def slots (l : Layout) (m : Arm64.Memory) : Slots :=
  ⟨toFp12 (element m l.left), toFp12 (element m l.right), fun i => read l m (.scratch i),
    toFp6 (readFp6 m l.result).bytes⟩

set_option maxRecDepth 17000
set_option maxHeartbeats 4000000

theorem slots_read (l : Layout) (m : Arm64.Memory) (a : Operand) : (slots l m).read a = read l m a := by
  cases a with
  | left i =>
    fin_cases i
    · change toFp6 (readFp6 m l.left).bytes = toFp6 (readFp6 m (l.left + 0#64)).bytes
      rw [BitVec.add_zero]
    · rfl
  | right i =>
    fin_cases i
    · change toFp6 (readFp6 m l.right).bytes = toFp6 (readFp6 m (l.right + 0#64)).bytes
      rw [BitVec.add_zero]
    · rfl
  | scratch i => rfl

private theorem evaluate_eq (l : Layout) (m : Arm64.Memory) (op : Operation) :
    op.evaluate (slots l m).read = op.evaluate (read l m) := by
  cases op <;> simp only [Operation.evaluate, slots_read]

theorem Step.keeps_operand {l : Layout} {site : Site} {m n : Arm64.Memory} (v : l.Valid)
    (h : Step l site m n) (a : Operand)
    (apartChild : ∀ p, (fullRegion (a.address l)).Contains p → ¬l.child.Contains p)
    (apartOutput : ∀ p, (fullRegion (a.address l)).Contains p → ¬(fullRegion (site.output.address l)).Contains p) :
    readFp6 n (a.address l) = readFp6 m (a.address l) :=
  fp6_bytes_agree _ _ (operand_valid v a) (fun p inside => h.frame p (apartChild p inside) (apartOutput p inside))

theorem Step.scratch_left {l : Layout} {op : Operation} {i : Fin 4} {m n : Arm64.Memory}
    (v : l.Valid) (h : Step l ⟨.scratch i, op⟩ m n) (j : Fin 2) :
    readFp6 n (coefficientAt l.left j) = readFp6 m (coefficientAt l.left j) :=
  h.keeps_operand v (.left j)
    (fun p x y => v.childLeft p ⟨y, coefficient_inside v.left j p x⟩)
    (fun p x y => v.workLeft p ⟨work_inside v i p y, coefficient_inside v.left j p x⟩)

theorem Step.scratch_right {l : Layout} {op : Operation} {i : Fin 4} {m n : Arm64.Memory}
    (v : l.Valid) (h : Step l ⟨.scratch i, op⟩ m n) (j : Fin 2) :
    readFp6 n (coefficientAt l.right j) = readFp6 m (coefficientAt l.right j) :=
  h.keeps_operand v (.right j)
    (fun p x y => v.childRight p ⟨y, coefficient_inside v.right j p x⟩)
    (fun p x y => v.workRight p ⟨work_inside v i p y, coefficient_inside v.right j p x⟩)

theorem Step.scratch_kept {l : Layout} {op : Operation} {i j : Fin 4} {m n : Arm64.Memory}
    (v : l.Valid) (h : Step l ⟨.scratch i, op⟩ m n) (apart : i ≠ j) :
    readFp6 n (workAt l j) = readFp6 m (workAt l j) :=
  h.keeps_operand v (.scratch j) (fun p x y => v.childWork p ⟨y, work_inside v j p x⟩)
    (fun p x y => work_disjoint v i j apart p ⟨y, x⟩)

theorem Step.low_keeps_work {l : Layout} {op : Operation} {m n : Arm64.Memory}
    (v : l.Valid) (h : Step l ⟨.low, op⟩ m n) (i : Fin 4) :
    readFp6 n (workAt l i) = readFp6 m (workAt l i) := by
  apply h.keeps_operand v (.scratch i) (fun p x y => v.childWork p ⟨y, work_inside v i p x⟩)
  intro p x y
  have atZero : coefficientAt l.result 0 = l.result := by simp [coefficientAt]
  have inner : (fullRegion l.result).Contains p := y
  exact v.workOut p ⟨work_inside v i p x, coefficient_inside v.result 0 p (atZero.symm ▸ inner)⟩

theorem Step.scratch_result {l : Layout} {op : Operation} {i : Fin 4} {m n : Arm64.Memory}
    (v : l.Valid) (h : Step l ⟨.scratch i, op⟩ m n) :
    readFp6 n l.result = readFp6 m l.result := by
  have first : coefficientAt l.result 0 = l.result := by simp [coefficientAt]
  have fit : (fullRegion l.result).Valid := first ▸ coefficient_valid v.result 0
  apply fp6_bytes_agree _ _ fit
  intro p inside
  have held : (whole l.result).Contains p := coefficient_inside v.result 0 p (first.symm ▸ inside)
  exact h.frame p (fun x => v.childOut p ⟨x, held⟩)
    (fun x => v.workOut p ⟨work_inside v i p x, held⟩)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 4500000 in
private theorem scratch_update {l : Layout} {op : Operation} {i : Fin 4} {m n : Arm64.Memory}
    (v : l.Valid) (h : Step l ⟨.scratch i, op⟩ m n) : slots l n = applySite ⟨.scratch i, op⟩ (slots l m) := by
  have first (j : Fin 2) := h.scratch_left v j
  have second (j : Fin 2) := h.scratch_right v j
  have rwL : element n l.left = element m l.left := by
    unfold element
    have low : readFp6 n l.left = readFp6 m l.left := by simpa [coefficientAt] using first 0
    rw [low, show readFp6 n (l.left + 288#64) = readFp6 m (l.left + 288#64) from first 1]
  have rwR : element n l.right = element m l.right := by
    unfold element
    have low : readFp6 n l.right = readFp6 m l.right := by simpa [coefficientAt] using second 0
    rw [low, show readFp6 n (l.right + 288#64) = readFp6 m (l.right + 288#64) from second 1]
  have updated : read l n (.scratch i) = op.evaluate (slots l m).read := by
    rw [evaluate_eq]
    exact recovered_value _ (validated_output _ _ h.value) _ h.value
  have work : (fun j => read l n (.scratch j)) = fun j =>
      if i = j then op.evaluate (slots l m).read else read l m (.scratch j) := by
    funext j
    by_cases eq : i = j
    · subst j
      simpa only [if_pos rfl] using updated
    · rw [if_neg eq]
      exact congrArg (toFp6 ∘ Coefficients.bytes) (h.scratch_kept v eq)
  unfold slots applySite Slots.write
  rw [rwL, rwR, h.scratch_result v]
  apply congrArg (fun work => Slots.mk (toFp12 (element m l.left)) (toFp12 (element m l.right)) work
    (toFp6 (readFp6 m l.result).bytes))
  exact work

def scratchPlan := plan.take 8

def lastSite : Site := ⟨.low, .add (.scratch 0) (.scratch 1)⟩

theorem plan_split : plan = scratchPlan ++ [lastSite] := rfl

theorem Flow.split {l : Layout} {a b : List Site} {m n : Arm64.Memory} (h : Flow l (a ++ b) m n) :
    ∃ k, Flow l a m k ∧ Flow l b k n := by
  induction a generalizing m with
  | nil => exact ⟨m, .nil _, h⟩
  | cons site tail ih =>
    cases h with
    | step front back =>
      obtain ⟨k, first, second⟩ := ih back
      exact ⟨k, .step front first, second⟩

theorem Flow.scratch_slots {l : Layout} {sites : List Site} {m n : Arm64.Memory}
    (v : l.Valid) (h : Flow l sites m n) (scratchOnly : ∀ s ∈ sites, ∃ i, s.output = .scratch i) :
    slots l n = sites.foldl (fun s site => applySite site s) (slots l m) := by
  induction h with
  | nil => rfl
  | @step site tail m n out front _ ih =>
    obtain ⟨i, scratch⟩ := scratchOnly site List.mem_cons_self
    obtain ⟨output, op⟩ := site
    change output = _ at scratch
    subst output
    rw [List.foldl_cons, ← scratch_update v front]
    exact ih (fun x hx => scratchOnly x (List.mem_cons_of_mem _ hx))

theorem Flow.canonical_scratch {l : Layout} {sites : List Site} {m n : Arm64.Memory} (i : Fin 4)
    (v : l.Valid) (h : Flow l sites m n) (scratchOnly : ∀ s ∈ sites, ∃ j, s.output = .scratch j)
    (initialized : (readFp6 m (workAt l i)).canonical ∨ ∃ s ∈ sites, s.output = .scratch i) :
    (readFp6 n (workAt l i)).canonical := by
  induction h with
  | nil => exact initialized.resolve_right (by simp)
  | @step site tail m n out front _ ih =>
    obtain ⟨j, scratch⟩ := scratchOnly site List.mem_cons_self
    obtain ⟨output, op⟩ := site
    change output = _ at scratch
    subst output
    apply ih (fun x hx => scratchOnly x (List.mem_cons_of_mem _ hx))
    by_cases equals : j = i
    · subst j
      exact .inl (validated_output _ _ front.value)
    · rcases initialized with before | ⟨later, used, here⟩
      · exact .inl ((front.scratch_kept v equals).symm ▸ before)
      · rcases List.mem_cons.mp used with head | held
        · subst later
          cases here
          exact (equals rfl).elim
        · exact .inr ⟨later, held, here⟩

private theorem prefix_scratch : ∀ s ∈ scratchPlan, ∃ i, s.output = .scratch i := by
  intro s member
  simp only [scratchPlan, plan, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem flow_result {l : Layout} {m n : Arm64.Memory} (v : l.Valid) (h : Flow l plan m n) :
    ((readFp6 n l.result).values, (readFp6 n (workAt l 2)).values) =
      reference (element m l.left) (element m l.right) := by
  rw [plan_split] at h
  obtain ⟨k, pre, suffix⟩ := h.split
  have state := pre.scratch_slots v prefix_scratch
  have canonical : (readFp6 k (workAt l 2)).canonical :=
    pre.canonical_scratch 2 v prefix_scratch (.inr ⟨⟨.scratch 2, .add (.left 0) (.left 1)⟩, by simp [scratchPlan, plan], rfl⟩)
  cases suffix with
  | step final rest =>
    cases rest
    have high := final.low_keeps_work v 2
    have middle : (readFp6 n (workAt l 2)).values = fromFp6 ((slots l k).work 2) := by
      rw [high]
      exact (decoded_values _ canonical).symm
    have low := final.value
    change (readFp6 n l.result).values = fromFp6 (lastSite.operation.evaluate (read l k)) at low
    change _ = fromFp12 (Fp12.mul (slots l m).a (slots l m).b)
    rw [low, middle, ← evaluate_eq, state, ← plan_reference (slots l m), plan_split, List.foldl_append]
    rfl

end Crypto.BlsFp12Mul
