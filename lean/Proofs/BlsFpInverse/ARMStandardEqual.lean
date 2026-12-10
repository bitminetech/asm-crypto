import Proofs.BlsFpInverse.ARMStandardPaired
import Proofs.BlsFpInverse.ARMStandardABI
import Proofs.ARM64.ImportedScheduledGuarantees
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFpInverse.ARM64.Standard

open Crypto.BlsFpInverse.Standard

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFpNeg.ARM64 (readWords)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

def Invocation.Environment {base : Address} (c : Invocation base) :=
  BorrowEnvironment (scope base c.cpu) (fun _ => True)

def inputBytes (s : State) : Crypto.BlsFpNeg.FieldElement := toLE 48 (inputValue s)
def resultBytes (initial out : State) : Crypto.BlsFpNeg.FieldElement :=
  toLE 48 (readWords out.mem (outputArea initial).base).value

structure Result {base : Address} (c : Invocation base) (out : State) : Prop where
  value : resultBytes c.cpu out = reference (inputBytes c.cpu)
  code : out.readReg64 .x0 = 0#64
  returns : out.pc = c.cpu.readReg64 .lr
  abi : ModeledCPUABI c.cpu out
  frame : ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  live : out.status = .Running

set_option maxHeartbeats 3000000 in
theorem realize {base : Address} (c : Invocation base) (env : c.Environment)
    {out : State} {events : List InstructionObservation}
    (native : LinkedExecution (imageAt base) c.cpu events out) (result : SerialResult c out) :
    ∃ actual, LinkedSchedule (imageAt base) env 0 c.cpu events actual ∧ Result c actual ∧
      ∀ e ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
  obtain ⟨actual, scheduled, cpu, memory⟩ := native.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  have dest : readWords out.mem (outputArea c.cpu).base = readWords actual.mem (outputArea c.cpu).base :=
    Crypto.BlsFpPow.ARM64.read_words_of_cells _ _ _ c.outputValid (by change 48 ≤ 48; decide)
      (fun p h => memory p (.inr (.inl h)))
  have abi := modeled_abi_of_projection c.cpu c.cpu out actual rfl cpu (serial_abi c native result)
  refine ⟨actual, scheduled, ⟨?_, ?_, ?_, abi, ?_, ?_⟩, native.borrowed_accesses c.permissions⟩
  · unfold resultBytes reference inputBytes
    rw [← dest, result.value, ofLE_toLE]
    have fits : inputValue c.cpu < 256 ^ 48 := by
      have bound := (readWords c.cpu.mem (inputArea c.cpu).base).value_lt
      rw [show Crypto.X25519.Add.B ^ 6 = 256 ^ 48 by decide] at bound
      exact bound
    rw [Nat.mod_eq_of_lt fits]
    rfl
  · have g : out.readReg64 .x0 = actual.readReg64 .x0 := by
      simpa only [projection_read64] using congrArg (fun (s : State) => s.readReg64 .x0) cpu
    exact g.symm.trans result.code
  · exact (congrArg State.pc cpu).symm.trans result.pc
  · intro p held stack output
    exact (memory p held).symm.trans (result.frame p stack output)
  · exact (congrArg State.status cpu).symm.trans result.live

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

namespace bls_fp_inverse

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    have own : SamePublic c c := ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨_, _, trace, bound, native, _, facts, _⟩ := paired own
    obtain ⟨out, scheduled, value, permitted⟩ := realize c env native facts
    exact ⟨out, trace, scheduled, bound, value,
      fun e seen a ha => (List.mem_singleton.mp ha).symm ▸ permitted e seen⟩
  · intro base c d envS envT shared _
    obtain ⟨_, _, trace, _, serialS, serialT, valueS, valueT⟩ := paired shared
    obtain ⟨outS, runS, _, _⟩ := realize c envS serialS valueS
    obtain ⟨outT, runT, _, _⟩ := realize d envT serialT valueT
    exact ⟨outS, outT, trace, trace.length, ⟨runS, rfl⟩, ⟨runT, rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal

end bls_fp_inverse
end Crypto.BlsFpInverse.ARM64.Standard
