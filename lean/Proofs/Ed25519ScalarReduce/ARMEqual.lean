import Proofs.Ed25519ScalarReduce.ARMClipped
import Models.ARM64CallFrame

namespace Crypto.Ed25519.ScalarReduce.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule Operation)
open Crypto.ARM64.CallFrame (State)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256 (BorrowedNative)

-- The pinned CPU has no FPCR field. The lifted schedule keeps an arbitrary
-- FPCR alongside the CPU and follows the same linked fetch and scalar steps.
inductive FramedSchedule {base : Addr} {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → State → List InstructionObservation → State → Prop where
  | nil (tick : Nat) (s : State) : FramedSchedule (base := base) env tick s [] s
  | step {tick : Nat} {s out : State} {op : Arm64.Instr} {text : Text} {tail}
      (form : Operation op)
      (live : (env.advance tick s.cpu).status = .Running)
      (site : (Text.program base text).fetch (env.advance tick s.cpu).pc = some op)
      (fetched : (Text.program base text).fetchMem (env.advance tick s.cpu).mem
        (env.advance tick s.cpu).pc = some op)
      (safe : ¬ DataRace (observedAccessEvent (instructionObservation op (env.advance tick s.cpu)))
        (env.event tick s.cpu))
      (rest : FramedSchedule (base := base) env (tick + 1) ⟨execute op (env.advance tick s.cpu), s.fpcr⟩ tail out) :
      FramedSchedule (base := base) env tick s (instructionObservation op (env.advance tick s.cpu) :: tail) out

theorem FramedSchedule.preservesFPCR {base scope env tick s events out}
    (run : @FramedSchedule base scope env tick s events out) : out.fpcr = s.fpcr := by
  induction run with
  | nil => rfl
  | step _ _ _ _ _ _ ih => exact ih

theorem frameSchedule {base scope env tick s events out}
    (run : @LinkedSchedule Text (Text.program base) scope env tick s events out) (fpcr : BitVec 32) :
    @FramedSchedule base scope env tick ⟨s, fpcr⟩ events ⟨out, fpcr⟩ := by
  induction run with
  | nil => exact .nil _ _
  | step form live site fetched _ safe _ ih => exact .step form live site fetched safe ih

def execution {base : Addr} (call : Invocation base) (env : call.Environment)
    (events : List InstructionObservation) (out : Arm64.State) : Prop :=
  LinkedSchedule (Text.program base) env 0 call.cpu events out ∧
    ∀ fpcr : BitVec 32, @FramedSchedule base _ env 0 ⟨call.cpu, fpcr⟩ events ⟨out, fpcr⟩

private theorem execution_of_schedule {base : Addr} {call : Invocation base} {env : call.Environment}
    {events out} (run : LinkedSchedule (Text.program base) env 0 call.cpu events out) :
    execution call env events out :=
  ⟨run, frameSchedule run⟩

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} call => scopeAt base call.cpu
  accesses event := [observedAccessEvent event]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound _ := 753
  scheduled := execution
  costed call env _ events out cost := execution call env events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

namespace ed25519_scalar_reduce

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun run => run.1)
  · intro base call env
    obtain ⟨out, run, result, access⟩ := call.scheduled_ambient env
    refine ⟨out, wholeEvents call.cpu, execution_of_schedule run, (whole_event_count _).le, result, ?_⟩
    intro event occurs a seen
    exact (List.mem_singleton.mp seen).symm ▸ access event occurs
  · intro base a b envA envB same _
    obtain ⟨outA, runA, _, _⟩ := a.scheduled_ambient envA
    obtain ⟨outB, runB, _, _⟩ := b.scheduled_ambient envB
    rw [← whole_events_public a b same] at runB
    exact ⟨outA, outB, wholeEvents a.cpu, (wholeEvents a.cpu).length, ⟨execution_of_schedule runA, rfl⟩, ⟨execution_of_schedule runB, rfl⟩⟩

end ed25519_scalar_reduce
end Crypto.Ed25519.ScalarReduce.ARM64

#print axioms Crypto.Ed25519.ScalarReduce.ARM64.ed25519_scalar_reduce.equal
