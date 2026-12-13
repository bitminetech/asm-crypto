import Proofs.BlsFp2MulStandard.Schedule
import Proofs.BlsFp2Mul.ScalarLayout

namespace Crypto.BlsFp2MulStandard

open Crypto.BlsFp2Mul (Layout FieldWrite fieldRegion pairRegion temporaryRegion coefficientAddress
  coeff_valid coeff_inside slotAddress slot_valid slot_inside slots_separate scratch_vs_coefficient fieldValue read_field_agree)
open Crypto.Baseline (Region)
open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg (Words)

def address (l : Layout) : Slot → Word
  | .left n => l.left + BitVec.ofNat 64 n
  | .right n => l.right + BitVec.ofNat 64 n
  | .temporary n => l.work + BitVec.ofNat 64 n
  | .result n => l.destination + BitVec.ofNat 64 n

structure Storage (l : Layout) (spill : Region) : Prop where
  valid : l.Valid
  outputLeft : (pairRegion l.destination).Disjoint (pairRegion l.left)
  outputRight : (pairRegion l.destination).Disjoint (pairRegion l.right)
  spillLeft : spill.Disjoint (pairRegion l.left)
  spillRight : spill.Disjoint (pairRegion l.right)
  spillOutput : spill.Disjoint (pairRegion l.destination)
  spillScratch : spill.Disjoint (temporaryRegion l.work)

def fields : List Slot :=
  [.left 0, .left 48, .right 0, .right 48, .temporary 0, .temporary 48, .temporary 96,
    .temporary 144, .result 0, .result 48]

def memoryValues (l : Layout) (m : Arm64.Memory) : Values := fun p => fieldValue m (address l p)

structure ScalarStep (s : Site) (l : Layout) (spill : Region) (before after : Arm64.Memory) where
  backing : Arm64.Memory
  written : Words
  store : FieldWrite backing after (address l s.arguments.result) written
  spillFrame : ∀ p, ¬ spill.Contains p → backing.cells p = before.cells p
  value : written.value = s.op.compute (memoryValues l before s.arguments.left)
    (memoryValues l before s.arguments.right)

theorem written_value {l : Layout} {spill : Region} {s : Site} {m n : Arm64.Memory}
    (step : ScalarStep s l spill m n) :
    memoryValues l n s.arguments.result =
      s.op.compute (memoryValues l m s.arguments.left) (memoryValues l m s.arguments.right) :=
  (congrArg Words.value step.store.result).trans step.value

theorem preserved_value {l : Layout} {spill : Region} {s : Site} {m n : Arm64.Memory}
    (step : ScalarStep s l spill m n) (p : Slot)
    (valid : (fieldRegion (address l p)).Valid)
    (separate : (fieldRegion (address l s.arguments.result)).Disjoint (fieldRegion (address l p)))
    (safe : spill.Disjoint (fieldRegion (address l p))) :
    memoryValues l n p = memoryValues l m p := by
  apply congrArg Words.value
  refine (step.store.read_other valid separate).trans ?_
  apply read_field_agree _ valid
  intro addr held
  exact step.spillFrame addr (fun changed => safe addr ⟨changed, held⟩)

theorem Storage.fieldValid {l : Layout} {spill : Region} (st : Storage l spill)
    (p : Slot) (tracked : p ∈ fields) : (fieldRegion (address l p)).Valid := by
  simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at tracked
  rcases tracked with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact coeff_valid l.left st.valid.inputA 0
  · exact coeff_valid l.left st.valid.inputA 1
  · exact coeff_valid l.right st.valid.inputB 0
  · exact coeff_valid l.right st.valid.inputB 1
  · exact slot_valid st.valid 0
  · exact slot_valid st.valid 1
  · exact slot_valid st.valid 2
  · exact slot_valid st.valid 3
  · exact coeff_valid l.destination st.valid.output 0
  · exact coeff_valid l.destination st.valid.output 1

theorem Storage.fieldSafe {l : Layout} {spill : Region} (st : Storage l spill)
    (p : Slot) (tracked : p ∈ fields) : spill.Disjoint (fieldRegion (address l p)) := by
  simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at tracked
  rcases tracked with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun q h => st.spillLeft q ⟨h.1, coeff_inside l.left st.valid.inputA 0 q h.2⟩
  · exact fun q h => st.spillLeft q ⟨h.1, coeff_inside l.left st.valid.inputA 1 q h.2⟩
  · exact fun q h => st.spillRight q ⟨h.1, coeff_inside l.right st.valid.inputB 0 q h.2⟩
  · exact fun q h => st.spillRight q ⟨h.1, coeff_inside l.right st.valid.inputB 1 q h.2⟩
  · exact fun q h => st.spillScratch q ⟨h.1, slot_inside st.valid 0 q h.2⟩
  · exact fun q h => st.spillScratch q ⟨h.1, slot_inside st.valid 1 q h.2⟩
  · exact fun q h => st.spillScratch q ⟨h.1, slot_inside st.valid 2 q h.2⟩
  · exact fun q h => st.spillScratch q ⟨h.1, slot_inside st.valid 3 q h.2⟩
  · exact fun q h => st.spillOutput q ⟨h.1, coeff_inside l.destination st.valid.output 0 q h.2⟩
  · exact fun q h => st.spillOutput q ⟨h.1, coeff_inside l.destination st.valid.output 1 q h.2⟩

inductive KnownSlot : Slot → Prop where
  | left (i : Fin 2) : KnownSlot (.left (48 * i.val))
  | right (i : Fin 2) : KnownSlot (.right (48 * i.val))
  | temp (i : Fin 4) : KnownSlot (.temporary (48 * i.val))
  | result (i : Fin 2) : KnownSlot (.result (48 * i.val))

inductive WriteSlot : Slot → Prop where
  | temp (i : Fin 4) : WriteSlot (.temporary (48 * i.val))
  | result (i : Fin 2) : WriteSlot (.result (48 * i.val))

theorem known_of_tracked {p : Slot} (tracked : p ∈ fields) : KnownSlot p := by
  simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at tracked
  rcases tracked with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .left 0
  · exact .left 1
  · exact .right 0
  · exact .right 1
  · exact .temp 0
  · exact .temp 1
  · exact .temp 2
  · exact .temp 3
  · exact .result 0
  · exact .result 1

theorem result_slot (s : Site) : WriteSlot s.arguments.result := by
  cases s
  · exact .temp 0
  · exact .temp 1
  · exact .temp 2
  · exact .temp 0
  · exact .temp 1
  · exact .temp 3
  · exact .result 1
  · exact .result 0

private theorem coefficients_apart {base : Word} (valid : (pairRegion base).Valid)
    (i j : Fin 2) (different : i ≠ j) :
    (fieldRegion (coefficientAddress base i)).Disjoint (fieldRegion (coefficientAddress base j)) := by
  have halves := Crypto.BlsFp12Conjugate.slices_disjoint (pairRegion base) 0 48 48 48 valid
    (by decide) (by change _ ≤ 96; decide) (by decide) (by decide)
  fin_cases i <;> fin_cases j
  · exact False.elim (different rfl)
  · exact halves
  · exact fun p h => halves p h.symm
  · exact False.elim (different rfl)

theorem Storage.fieldSeparate {l : Layout} {spill : Region} (st : Storage l spill)
    {w p : Slot} (written : WriteSlot w) (tracked : KnownSlot p) (distinct : p ≠ w) :
    (fieldRegion (address l w)).Disjoint (fieldRegion (address l p)) := by
  cases written with
  | temp i =>
    cases tracked with
    | left j => exact scratch_vs_coefficient st.valid _ st.valid.inputA st.valid.separateA i j
    | right j => exact scratch_vs_coefficient st.valid _ st.valid.inputB st.valid.separateB i j
    | result j => exact scratch_vs_coefficient st.valid _ st.valid.output st.valid.separateOut i j
    | temp j => exact slots_separate st.valid i j (fun same => distinct (same ▸ rfl))
  | result i =>
    cases tracked with
    | left j =>
      exact fun a h => st.outputLeft a
        ⟨coeff_inside _ st.valid.output i a h.1, coeff_inside _ st.valid.inputA j a h.2⟩
    | right j =>
      exact fun a h => st.outputRight a
        ⟨coeff_inside _ st.valid.output i a h.1, coeff_inside _ st.valid.inputB j a h.2⟩
    | temp j =>
      exact fun a h => scratch_vs_coefficient st.valid _ st.valid.output st.valid.separateOut j i a h.symm
    | result j => exact coefficients_apart st.valid.output i j (fun same => distinct (same ▸ rfl))

def Ready (l : Layout) (m : Arm64.Memory) (v : Values) : Prop :=
  ∀ p ∈ fields, memoryValues l m p = v p

theorem operands_tracked (s : Site) : s.arguments.left ∈ fields ∧ s.arguments.right ∈ fields := by
  cases s <;> decide

theorem write_tracked (s : Site) : s.arguments.result ∈ fields := by
  cases s <;> decide

theorem ready_step {l : Layout} {spill : Region} {s : Site} {m n : Arm64.Memory}
    {v : Values} (step : ScalarStep s l spill m n) (current : Ready l m v)
    (valid : ∀ p ∈ fields, (fieldRegion (address l p)).Valid)
    (separate : ∀ p ∈ fields, p ≠ s.arguments.result →
      (fieldRegion (address l s.arguments.result)).Disjoint (fieldRegion (address l p)))
    (safe : ∀ p ∈ fields, spill.Disjoint (fieldRegion (address l p))) :
    Ready l n (arithmeticStep Operation.compute v s) := by
  intro p tracked
  by_cases matched : p = s.arguments.result
  · subst p
    rw [written_value step, current _ (operands_tracked s).1, current _ (operands_tracked s).2]
    simp only [arithmeticStep, if_true]
  · rw [preserved_value step _ (valid p tracked) (separate p tracked matched) (safe p tracked), current _ tracked]
    simp only [arithmeticStep, if_neg matched]

inductive ScalarSchedule (l : Layout) (spill : Region) : List Site → Arm64.Memory → Arm64.Memory → Prop where
  | done (m : Arm64.Memory) : ScalarSchedule l spill [] m m
  | next {s : Site} {tail : List Site} {m n last : Arm64.Memory} :
      ScalarStep s l spill m n → ScalarSchedule l spill tail n last → ScalarSchedule l spill (s :: tail) m last

theorem scheduled_values {l : Layout} {spill : Region} {m out : Arm64.Memory}
    {order : List Site} {v : Values} (st : Storage l spill) (ready : Ready l m v)
    (run : ScalarSchedule l spill order m out) :
    Ready l out (order.foldl (arithmeticStep Operation.compute) v) := by
  induction run generalizing v with
  | done => exact ready
  | next step _ ih =>
    apply ih
    exact ready_step step ready st.fieldValid
      (fun _ hit different => st.fieldSeparate (result_slot _) (known_of_tracked hit) different) st.fieldSafe

theorem scheduled_result {l : Layout} {spill : Region} {m out : Arm64.Memory}
    (st : Storage l spill) (run : ScalarSchedule l spill sites m out) :
    (memoryValues l out (.result 0), memoryValues l out (.result 48)) = arithmeticResult (memoryValues l m) := by
  have modeled := scheduled_values st (fun _ _ => rfl) run
  exact Prod.ext (modeled _ (by decide)) (modeled _ (by decide))

def Initialized (l : Layout) (m : Arm64.Memory) (slots : List Slot) : Prop :=
  ∀ p ∈ slots, p ∈ fields ∧ memoryValues l m p < BlsFpNeg.modulus

theorem Operation.bounded (op : Operation) (a b : Nat) : op.compute a b < BlsFpNeg.modulus := by
  cases op
  · exact Crypto.BlsFp2Mul.add_bound _ _
  · exact Crypto.BlsFp2Mul.subtract_bound _ _
  · exact Crypto.BlsFp2Mul.multiply_bound _ _

theorem Initialized.step {l : Layout} {spill : Region} {m n : Arm64.Memory} {s : Site} {slots : List Slot}
    (known : Initialized l m slots) (st : Storage l spill) (call : ScalarStep s l spill m n) :
    Initialized l n (s.arguments.result :: slots) := by
  intro p present
  by_cases written : p = s.arguments.result
  · subst p
    exact ⟨write_tracked s, (written_value call).symm ▸ s.op.bounded _ _⟩
  · obtain ⟨tracked, bound⟩ := known p ((List.mem_cons.mp present).resolve_left written)
    have same := preserved_value call p (st.fieldValid p tracked)
      (st.fieldSeparate (result_slot s) (known_of_tracked tracked) written) (st.fieldSafe p tracked)
    exact ⟨tracked, same.symm ▸ bound⟩

def inputSlots : List Slot := [.left 0, .left 48, .right 0, .right 48]

theorem inputs_initialized {l : Layout} {m : Arm64.Memory}
    (a0 : memoryValues l m (.left 0) < BlsFpNeg.modulus)
    (a1 : memoryValues l m (.left 48) < BlsFpNeg.modulus)
    (b0 : memoryValues l m (.right 0) < BlsFpNeg.modulus)
    (b1 : memoryValues l m (.right 48) < BlsFpNeg.modulus) : Initialized l m inputSlots := by
  intro p present
  simp only [inputSlots, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl
  · exact ⟨by decide, a0⟩
  · exact ⟨by decide, a1⟩
  · exact ⟨by decide, b0⟩
  · exact ⟨by decide, b1⟩

#print axioms scheduled_result

end Crypto.BlsFp2MulStandard
