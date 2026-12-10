import Proofs.BlsFpPow.ARMStandardWholePublic
import Proofs.ARM64.ImportedScheduledGuarantees
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFpPow.ARM64.Standard
open Arm64
open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFpNeg.ARM64 (readWords)

def Invocation.Environment {base : Word} (c : Invocation base) :=
  BorrowEnvironment (scope base c.cpu) (fun _ => True)

structure SamePublic {base : Word} (c d : Invocation base) : Prop where
  stack : c.cpu.sp = d.cpu.sp
  input : (inputArea c.cpu).base = (inputArea d.cpu).base
  exponentPointer : (exponentArea c.cpu).base = (exponentArea d.cpu).base
  exponent : c.exponentWords.value = d.exponentWords.value
  output : (outputArea c.cpu).base = (outputArea d.cpu).base
  link : c.cpu.readReg64 .lr = d.cpu.readReg64 .lr

def instructionBound : Nat := 230000

structure ScheduledResult {base : Word} (c : Invocation base) (out : State) : Prop where
  value : resultBytes c.cpu out = reference (inputBytes c.cpu) (exponentBytes c)
  returns : out.pc = c.cpu.readReg64 .lr
  active : out.status = .Running
  status : out.readReg64 .x0 = 0#64
  abi : ModeledCPUABI c.cpu out
  frame : ∀ p, (scope base c.cpu).protected p → ¬(Crypto.BlsFpPow.ARM64.fullStack c.cpu).Contains p →
    ¬(outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

private theorem self_public {base : Word} (c : Invocation base) : SamePublic c c :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem realize_value {base : Word} (c : Invocation base) (env : c.Environment)
    {out : State} {observed : List InstructionObservation}
    (native : LinkedExecution (imageAt base) c.cpu observed out) (result : FunctionalResult c out) :
    ∃ actual, LinkedSchedule (imageAt base) env 0 c.cpu observed actual ∧ ScheduledResult c actual ∧
      ∀ e ∈ observed, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
  obtain ⟨actual, scheduled, cpu, memory⟩ := native.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  have destination : readWords out.mem (outputArea c.cpu).base = readWords actual.mem (outputArea c.cpu).base :=
    read_words_of_cells _ _ _ c.validOutput (by change 48 ≤ 48; decide) (fun p h => memory p (.inr (.inl h)))
  have abi := modeled_abi_of_projection c.cpu c.cpu out actual rfl cpu result.abi
  refine ⟨actual, scheduled, ⟨?_, ?_, ?_, ?_, abi, ?_⟩, native.borrowed_accesses c.permissions⟩
  · unfold resultBytes
    rw [← destination]
    exact result.value
  · exact (congrArg State.pc cpu).symm.trans result.returns
  · exact (congrArg State.status cpu).symm.trans result.active
  · exact (projection_read64 actual _).symm.trans ((congrArg (fun s => s.readReg64 .x0) cpu).symm.trans
      ((projection_read64 out _).trans result.status))
  · intro p held outside outputApart
    exact (memory p held).symm.trans (result.frame p outside outputApart)


private theorem run_call {base : Word} (c : Invocation base) (env : c.Environment) :
    ∃ out trace, LinkedSchedule (imageAt base) env 0 c.cpu trace out ∧ trace.length ≤ instructionBound ∧ ScheduledResult c out ∧
      ∀ e ∈ trace, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
  obtain ⟨_, _, events, bound, first, _, facts, _⟩ := whole_paired c c ⟨rfl, rfl⟩ rfl rfl rfl rfl
  obtain ⟨out, actual, value, permitted⟩ := realize_value c env first facts
  exact ⟨out, events, actual, bound, value, permitted⟩

private theorem scheduled_trace_paired {base : Word} {c d : Invocation base} (same : SamePublic c d)
    (envS : c.Environment) (envT : d.Environment) :
    ∃ outS outT events, LinkedSchedule (imageAt base) envS 0 c.cpu events outS ∧
      LinkedSchedule (imageAt base) envT 0 d.cpu events outT := by
  obtain ⟨_, _, events, _, walkS, walkT, _, _⟩ := whole_paired c d ⟨same.stack, same.input⟩
    same.exponentPointer same.output same.exponent same.link
  obtain ⟨outS, scheduleS, _, _⟩ := walkS.scheduled envS c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  obtain ⟨outT, scheduleT, _, _⟩ := walkT.scheduled envT d.permissions 0 d.cpu rfl (fun _ _ => rfl)
  exact ⟨outS, outT, events, scheduleS, scheduleT⟩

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
  result := ScheduledResult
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
end Crypto.BlsFpPow.ARM64.Standard
