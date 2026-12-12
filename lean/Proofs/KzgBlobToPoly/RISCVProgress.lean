import Proofs.KzgBlobToPoly.RISCVInput
import Proofs.KzgBlobToPoly.RISCVIterationTail

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (enteredFrame enteredFrame_outside)
open Crypto.Kzg.FrFromBytes (parse)
open Crypto.Kzg.FrFromBytes.RISCV64 (encode)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

def outputs {base : Addr} (c : Invocation base) := writtenPrefix (inputs c)

theorem outputs_bounded {base : Addr} (c : Invocation base) : (outputs c).length ≤ c.n := by
  exact (prefix_bounded (inputs c)).trans_eq (inputs_length c)

theorem parse_accepts {base : Addr} (c : Invocation base) {i : Nat}
    (inPrefix : i < (outputs c).length) :
    parse (digestAt c.cpu.mem (inputAt c i).base) = (outputs c)[i]? := by
  obtain ⟨raw, whereRaw, value⟩ := prefix_accepted (inputs c) i inPrefix
  have hi := Nat.lt_of_lt_of_le inPrefix (outputs_bounded c)
  have same := Option.some.inj ((inputs_lookup c hi).symm.trans whereRaw)
  rw [same]
  exact value

theorem parse_rejects {base : Addr} (c : Invocation base) {i : Nat}
    (length : i = (outputs c).length) (inInput : i < c.n) :
    parse (digestAt c.cpu.mem (inputAt c i).base) = none := by
  have excess : (outputs c).length < (inputs c).length := by rw [← length, inputs_length]; exact inInput
  obtain ⟨raw, whereRaw, invalid⟩ := prefix_first_reject (inputs c) excess
  change (inputs c)[(outputs c).length]? = some raw at whereRaw
  rw [← length] at whereRaw
  have same := Option.some.inj ((inputs_lookup c inInput).symm.trans whereRaw)
  rw [same]
  exact invalid

structure Progress {base : Addr} (c : Invocation base) (s : CPU) (i : Nat) : Prop where
  resources : ParserResources c s
  filled : ∀ j < i,
    some (encode (readLimbs s.mem (outputAt c j).base)) = (outputs c)[j]?
  untouchedOutput : ∀ j, i ≤ j → j < c.n → ∀ p, (outputAt c j).Contains p →
    s.mem.cells p = c.cpu.mem.cells p
  frame : ∀ p, ¬(stackArea c.cpu).Contains p → ¬(outputArea c.cpu c.n).Contains p →
    s.mem.cells p = c.cpu.mem.cells p
  keptInput : ∀ p, (inputArea c.cpu c.n).Contains p → s.mem.cells p = c.cpu.mem.cells p
  saved : ∀ p, (savedArea c.cpu).Contains p → s.mem.cells p = (entered c.cpu).mem.cells p

private theorem memory_enter {base : Addr} (c : Invocation base) (p : Addr)
    (away : ¬(savedArea c.cpu).Contains p) : (entered c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have offset := caller_outside_delta _ (saved_valid c) p away
  change 112 ≤ (p - (c.cpu.reg 2#5 - 112#64)).toNat at offset
  have needed : 104 ≤ (p - (c.cpu.reg 2#5 - BitVec.ofNat 64 (Crypto.HMACSHA256.RISCV64.HmacRoutine.key.frameSize) +
      BitVec.ofNat 64 (Crypto.HMACSHA256.RISCV64.HmacRoutine.key.savedOffset))).toNat := by
    change 104 ≤ (p - (c.cpu.reg 2#5 - 112#64 + 0#64)).toNat
    rw [BitVec.add_zero]
    omega
  exact enteredFrame_outside .key c.cpu p needed

theorem progress_start {base : Addr} (c : Invocation base)
    {events : List (List Access)} (ran : Path base c.cpu events (entered c.cpu)) :
    Progress c (entered c.cpu) 0 := by
  have pool : ∀ p, (poolArea base).Contains p → (entered c.cpu).mem.cells p = c.cpu.mem.cells p := by
    intro p hit
    exact memory_enter c p (fun saved => c.separated p (.inr (.inl hit)) (.inl (saved_inside c p saved)))
  have radix : ∀ p, (radixArea base).Contains p → (entered c.cpu).mem.cells p = c.cpu.mem.cells p := by
    intro p hit
    exact memory_enter c p (fun saved => c.separated p (.inr (.inr (.inl hit))) (.inl (saved_inside c p saved)))
  refine ⟨c.resources.advance ran pool radix, ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
  · intro j impossible; omega
  · intro j _ hj p held
    exact memory_enter c p (fun saved =>
      c.stackOutput p ⟨saved_inside c p saved, value_inside c.outputValid hj p held⟩)
  · intro p away _
    exact memory_enter c p (mt (saved_inside c p) away)
  · intro p held
    exact memory_enter c p (fun saved =>
      c.separated p (.inr (.inr (.inr (.inl held)))) (.inl (saved_inside c p saved)))

private theorem child_stack_inside {base : Addr} (c : Invocation base) (p : Addr)
    (held : (Crypto.HMACSHA256.regionSlice (stackArea c.cpu) 0 224).Contains p) :
    (stackArea c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.stack_valid (by change 0 + 224 ≤ 336; decide) p held

theorem Iteration.keeps_other_slot {base : Addr} {c : Invocation base} {s out : CPU}
    {i j : Nat} {events : List (List Access)} (step : Iteration c s out i events)
    (hi : i < c.n) (hj : j < c.n) (distinct : j ≠ i) (p : Addr) (held : (outputAt c j).Contains p) :
    out.mem.cells p = s.mem.cells p := by
  apply step.frame p
  · intro inside
    exact c.stackOutput p ⟨child_stack_inside c p inside, value_inside c.outputValid hj p held⟩
  · intro inside
    rcases Nat.lt_or_gt_of_ne distinct with order | order
    · exact values_separate c.outputValid order hi p ⟨held, inside⟩
    · exact values_separate c.outputValid order hj p ⟨inside, held⟩

private theorem Iteration.keeps_outer {base : Addr} {c : Invocation base} {s out : CPU}
    {i : Nat} {events : List (List Access)} (step : Iteration c s out i events)
    (hi : i < c.n) (p : Addr) (stack : ¬(stackArea c.cpu).Contains p)
    (output : ¬(outputArea c.cpu c.n).Contains p) : out.mem.cells p = s.mem.cells p :=
  step.frame p (mt (child_stack_inside c p) stack) (mt (value_inside c.outputValid hi p) output)

theorem Progress.accept {base : Addr} {c : Invocation base} {s out : CPU}
    {i : Nat} {events : List (List Access)} (progress : Progress c s i)
    (step : Iteration c s out i events) (inside : i < (outputs c).length) :
    Progress c out (i + 1) := by
  have hi := Nat.lt_of_lt_of_le inside (outputs_bounded c)
  have entry := input_preserved hi progress.keptInput
  refine ⟨step.resources hi progress.resources, ?_, ?_, ?_, ?_, ?_⟩
  · intro j processed
    by_cases isLast : j = i
    · subst j
      have filled := getElem?_pos (outputs c) i inside
      have parsed := (congrArg parse entry).trans (parse_accepts c inside)
      rw [filled] at parsed
      have bytes := step.bytes
      rw [parsed] at bytes
      rw [bytes, filled]
    · have old : j < i := by omega
      rw [outputAt, read_limbs_same (value_valid c.outputValid (Nat.lt_trans old hi)) (by change 32 ≤ 32; decide)
        (step.keeps_other_slot hi (Nat.lt_trans old hi) isLast)]
      exact progress.filled j old
  · intro j future hj p held
    exact (step.keeps_other_slot hi hj (by omega) p held).trans (progress.untouchedOutput j (by omega) hj p held)
  · intro p stack output
    exact (step.keeps_outer hi p stack output).trans (progress.frame p stack output)
  · intro p held
    exact (step.keeps_input hi p held).trans (progress.keptInput p held)
  · intro p held
    exact (step.keeps_saved hi p held).trans (progress.saved p held)

theorem Progress.reject {base : Addr} {c : Invocation base} {s out : CPU}
    {i : Nat} {events : List (List Access)} (progress : Progress c s i)
    (step : Iteration c s out i events) (firstBad : i = (outputs c).length) (hi : i < c.n) :
    Progress c out i := by
  have parsed := (congrArg parse (input_preserved hi progress.keptInput)).trans (parse_rejects c firstBad hi)
  have bytes := step.bytes
  rw [parsed] at bytes
  refine ⟨step.resources hi progress.resources, ?_, ?_, ?_, ?_, ?_⟩
  · intro j old
    have hj := Nat.lt_trans old hi
    rw [outputAt, read_limbs_same (value_valid c.outputValid hj) (by change 32 ≤ 32; decide)
      (step.keeps_other_slot hi hj (by omega))]
    exact progress.filled j old
  · intro j future hj p held
    have same : out.mem.cells p = s.mem.cells p := by
      by_cases here : j = i
      · subst j
        exact bytes p held
      · exact step.keeps_other_slot hi hj here p held
    exact same.trans (progress.untouchedOutput j future hj p held)
  · intro p stack output
    exact (step.keeps_outer hi p stack output).trans (progress.frame p stack output)
  · intro p held
    exact (step.keeps_input hi p held).trans (progress.keptInput p held)
  · intro p held
    exact (step.keeps_saved hi p held).trans (progress.saved p held)

theorem Progress.with_memory {base : Addr} {c : Invocation base} {s out : CPU} {i : Nat}
    (progress : Progress c s i) (memory : out.mem = s.mem) : Progress c out i := by
  refine ⟨progress.resources.same_memory memory, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [memory]
  exact progress.filled
  exact progress.untouchedOutput
  exact progress.frame
  exact progress.keptInput
  exact progress.saved

end Crypto.Kzg.BlobToPoly.RISCV64
