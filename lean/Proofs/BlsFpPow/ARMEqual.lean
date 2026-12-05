import Proofs.BlsFpPow.ARMWholePublic
import Proofs.HMACSHA256.BorrowedNative
import Reference.BlsFpPow

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFpNeg (FieldElement Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open EthLib.Base.ByteOrder (toLE ofLE ofLE_toLE)

def encoded (w : Words) : FieldElement := toLE 48 w.value
def inputBytes (s : State) : FieldElement := encoded (readWords s.mem (inputArea s).base)
def exponentBytes {base : Word} (c : Invocation base) : FieldElement := encoded c.exponentWords
def resultBytes (s out : State) : FieldElement := encoded (readWords out.mem (outputArea s).base)

structure Result {base : Word} (c : Invocation base) (out : State) : Prop where
  value : resultBytes c.cpu out = reference (inputBytes c.cpu) (exponentBytes c)
  returns : out.pc = c.cpu.readReg64 .lr
  active : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  frame : ∀ p, (scope base c.cpu).protected p → ¬(fullStack c.cpu).Contains p →
    ¬(outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

private theorem decode_encoded (w : Words) : ofLE (encoded w) = w.value := by
  rw [encoded, ofLE_toLE]
  exact Nat.mod_eq_of_lt w.value_lt

private theorem scheduled_reference {base : Word} {c : Invocation base} {out : State} (v : ScheduledValue c out) :
    Result c out := by
  refine ⟨?_, v.pc, v.live, v.abi, v.frame⟩
  unfold resultBytes encoded
  rw [v.value]
  unfold reference inputBytes exponentBytes exponentValue
  rw [decode_encoded, decode_encoded]
  rfl

private theorem self_public {base : Word} (c : Invocation base) : SamePublic c c :=
  ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

private theorem run_call {base : Word} (c : Invocation base) (env : c.Environment) :
    ∃ out trace, LinkedSchedule (imageAt base) env 0 c.cpu trace out ∧ trace.length ≤ instructionBound ∧ Result c out ∧
      ∀ e ∈ trace, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
  obtain ⟨_, _, events, bound, first, _, facts, _⟩ := whole_paired (self_public c)
  obtain ⟨out, actual, value, permitted⟩ := realize_value c env first facts
  exact ⟨out, events, actual, bound, scheduled_reference value, permitted⟩

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.accesses tick s trivial
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := fun {base} c env events out => LinkedSchedule (imageAt base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ cost = events.length
  samePublic := SamePublic

namespace bls_fp_pow

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨out, events, run, count, value, grants⟩ := run_call c env
    exact ⟨out, events, run, count, value, fun e seen a ha => (List.mem_singleton.mp ha).symm ▸ grants e seen⟩
  · intro base c d envS envT same _
    obtain ⟨outS, outT, events, runS, runT⟩ := scheduled_trace_paired same envS envT
    exact ⟨outS, outT, events, events.length, ⟨runS, rfl⟩, ⟨runT, rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal

end bls_fp_pow
end Crypto.BlsFpPow.ARM64
