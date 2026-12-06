import Proofs.KzgBlobToPoly.X86Input
import Proofs.KzgBlobToPoly.X86IterationTail
import Proofs.HMACSHA256.X86FrameMemory

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.X86_64

open X86
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open EthLib.Base.ByteOrder (toLE)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint stackRegion_slice)
open Crypto.HMACSHA256.X86_64 (enteredFrame frame_saved_outside savedBase)
open Crypto.Kzg.FrFromBytes (parse)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

def outputs {base : Val} (c : Invocation base) := writtenPrefix (inputs c)

theorem outputs_bounded {base : Val} (c : Invocation base) : (outputs c).length ≤ c.n := by
  exact (prefix_bounded (inputs c)).trans_eq (inputs_length c)

theorem parse_accepts {base : Val} (c : Invocation base) {i : Nat}
    (inPrefix : i < (outputs c).length) :
    parse (digestAt (byteView c.cpu.mem) (inputAt c i).base) = (outputs c)[i]? := by
  obtain ⟨raw, whereRaw, value⟩ := prefix_accepted (inputs c) i inPrefix
  have hi := Nat.lt_of_lt_of_le inPrefix (outputs_bounded c)
  have same := Option.some.inj ((inputs_lookup c hi).symm.trans whereRaw)
  rw [same]
  exact value

theorem parse_rejects {base : Val} (c : Invocation base) {i : Nat}
    (length : i = (outputs c).length) (inInput : i < c.n) :
    parse (digestAt (byteView c.cpu.mem) (inputAt c i).base) = none := by
  have excess : (outputs c).length < (inputs c).length := by rw [← length, inputs_length]; exact inInput
  obtain ⟨raw, whereRaw, invalid⟩ := prefix_first_reject (inputs c) excess
  change (inputs c)[(outputs c).length]? = some raw at whereRaw
  rw [← length] at whereRaw
  have same := Option.some.inj ((inputs_lookup c inInput).symm.trans whereRaw)
  rw [same]
  exact invalid

def savedArea (s : Cpu) := regionSlice (stackArea s) 152 48

structure Progress {base : Val} (c : Invocation base) (s : Cpu) (i : Nat) : Prop where
  resources : ParserResources c s
  filled : ∀ j < i,
    some (toLE 32 (readLimbs s.mem (outputAt c j).base).value) = (outputs c)[j]?
  untouchedOutput : ∀ j, i ≤ j → j < c.n → ∀ p, (outputAt c j).Contains p →
    s.mem.read p = c.cpu.mem.read p
  frame : ∀ p, ¬(stackArea c.cpu).Contains p → ¬(outputArea c.cpu c.n).Contains p →
    s.mem.read p = c.cpu.mem.read p
  keptInput : ∀ p, (inputArea c.cpu c.n).Contains p → s.mem.read p = c.cpu.mem.read p
  saved : ∀ p, (savedArea c.cpu).Contains p → s.mem.read p = (entered c.cpu).mem.read p

theorem saved_base (s : Cpu) : (savedArea s).base = savedBase s :=
  congrArg Region.base (stackRegion_slice (s.regs.get .rsp) 200 152 48 (by decide))

theorem saved_valid {base : Val} (c : Invocation base) : (savedArea c.cpu).Valid :=
  regionSlice_valid _ _ _ c.stack_valid (by change 152 + 48 ≤ 200; decide)

theorem saved_inside {base : Val} (c : Invocation base) (p : Val) (held : (savedArea c.cpu).Contains p) :
    (stackArea c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.stack_valid (by change 152 + 48 ≤ 200; decide) p held

theorem entered_memory (s : Cpu) (live : s.ms = none) : (entered s).mem = (enteredFrame .key s).mem :=
  (enter_fields s live).memory

private theorem memory_enter {base : Val} (c : Invocation base) (p : Val)
    (away : ¬(savedArea c.cpu).Contains p) : (entered c.cpu).mem.read p = c.cpu.mem.read p := by
  have offset := caller_outside_delta _ (saved_valid c) p away
  rw [saved_base] at offset
  rw [entered_memory _ c.live]
  exact frame_saved_outside .key c.cpu p offset

theorem progress_start {base : Val} (c : Invocation base) : Progress c (entered c.cpu) 0 := by
  refine ⟨c.resources.advance (entry_path c), ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
  · intro j impossible; omega
  · intro j _ hj p held
    exact memory_enter c p (fun saved =>
      c.stackOutput p ⟨saved_inside c p saved, value_inside c.outputValid hj p held⟩)
  · intro p away _
    exact memory_enter c p (mt (saved_inside c p) away)
  · intro p held
    exact memory_enter c p (fun saved => c.stackInput p ⟨saved_inside c p saved, held⟩)

theorem Iteration.keeps_saved {base : Val} {c : Invocation base} {s out : Cpu}
    {i : Nat} {events : List Event} (run : Iteration c s out i events)
    (inside : i < c.n) (p : Val) (held : (savedArea c.cpu).Contains p) :
    out.mem.read p = s.mem.read p := by
  apply run.frame p
  · intro cut
    exact regionSlices_disjoint _ 0 144 152 48 c.stack_valid (by decide)
      (by change 152 + 48 ≤ 200; decide) p ⟨cut, held⟩
  · exact fun cut => c.stackOutput p ⟨saved_inside c p held, value_inside c.outputValid inside p cut⟩

theorem Iteration.keeps_input {base : Val} {c : Invocation base} {s out : Cpu}
    {i : Nat} {events : List Event} (run : Iteration c s out i events)
    (_ : i < c.n) (p : Val) (held : (inputArea c.cpu c.n).Contains p) :
    out.mem.read p = s.mem.read p :=
  run.path.keeps_unwritable p (c.input_unwritable p held)

private theorem child_stack_inside {base : Val} (c : Invocation base) (p : Val)
    (held : (childArea c.cpu).Contains p) :
    (stackArea c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.stack_valid (by change 0 + 144 ≤ 200; decide) p held

theorem Iteration.keeps_other_slot {base : Val} {c : Invocation base} {s out : Cpu}
    {i j : Nat} {events : List Event} (step : Iteration c s out i events)
    (hi : i < c.n) (hj : j < c.n) (distinct : j ≠ i) (p : Val) (held : (outputAt c j).Contains p) :
    out.mem.read p = s.mem.read p := by
  apply step.frame p
  · intro inside
    exact c.stackOutput p ⟨child_stack_inside c p inside, value_inside c.outputValid hj p held⟩
  · intro inside
    rcases Nat.lt_or_gt_of_ne distinct with order | order
    · exact values_separate c.outputValid order hi p ⟨held, inside⟩
    · exact values_separate c.outputValid order hj p ⟨inside, held⟩

private theorem Iteration.keeps_outer {base : Val} {c : Invocation base} {s out : Cpu}
    {i : Nat} {events : List Event} (step : Iteration c s out i events)
    (hi : i < c.n) (p : Val) (stack : ¬(stackArea c.cpu).Contains p)
    (output : ¬(outputArea c.cpu c.n).Contains p) : out.mem.read p = s.mem.read p :=
  step.frame p (mt (child_stack_inside c p) stack) (mt (value_inside c.outputValid hi p) output)

theorem Progress.accept {base : Val} {c : Invocation base} {s out : Cpu}
    {i : Nat} {events : List Event} (progress : Progress c s i)
    (step : Iteration c s out i events) (inside : i < (outputs c).length) :
    Progress c out (i + 1) := by
  have hi := Nat.lt_of_lt_of_le inside (outputs_bounded c)
  have entry := input_preserved hi progress.keptInput
  refine ⟨progress.resources.advance step.path, ?_, ?_, ?_, ?_, ?_⟩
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

theorem Progress.reject {base : Val} {c : Invocation base} {s out : Cpu}
    {i : Nat} {events : List Event} (progress : Progress c s i)
    (step : Iteration c s out i events) (firstBad : i = (outputs c).length) (hi : i < c.n) :
    Progress c out i := by
  have parsed := (congrArg parse (input_preserved hi progress.keptInput)).trans (parse_rejects c firstBad hi)
  have bytes := step.bytes
  rw [parsed] at bytes
  refine ⟨progress.resources.advance step.path, ?_, ?_, ?_, ?_, ?_⟩
  · intro j old
    have hj := Nat.lt_trans old hi
    rw [outputAt, read_limbs_same (value_valid c.outputValid hj) (by change 32 ≤ 32; decide)
      (step.keeps_other_slot hi hj (by omega))]
    exact progress.filled j old
  · intro j future hj p held
    have same : out.mem.read p = s.mem.read p := by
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

theorem Progress.with_memory {base : Val} {c : Invocation base} {s out : Cpu} {i : Nat}
    (progress : Progress c s i) (memory : out.mem = s.mem) : Progress c out i := by
  have res := progress.resources
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Crypto.X86_64.FieldReplay.loaded, Crypto.Kzg.FrMul.X86_64.constantWord,
      Crypto.Kzg.FrMul.X86_64.correctionConstants, memory]
  exact res.loaded
  exact res.radix
  exact res.modulus
  exact res.inverse
  exact progress.filled
  exact progress.untouchedOutput
  exact progress.frame
  exact progress.keptInput
  exact progress.saved

end Crypto.Kzg.BlobToPoly.X86_64
