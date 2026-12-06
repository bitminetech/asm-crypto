import Proofs.Ed25519ScalarReduce.ARMScheduled
import Proofs.Ed25519ScalarReduce.ARMTailTrace

namespace Crypto.Ed25519.ScalarReduce.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)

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
  stepBound _ := 752
  scheduled := fun {base} call env events out => LinkedSchedule (Text.program base) env 0 call.cpu events out
  costed := fun {base} call env _ events out cost =>
    LinkedSchedule (Text.program base) env 0 call.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

namespace ed25519_scalar_reduce

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun run => run.1)
  · intro base call env
    obtain ⟨out, run, result, access⟩ := call.scheduled env
    refine ⟨out, wholeEvents call.cpu, run, (whole_event_count _).le, result, ?_⟩
    intro event occurs a seen
    exact (List.mem_singleton.mp seen).symm ▸ access event occurs
  · intro base a b envA envB same _
    obtain ⟨outA, runA, _, _⟩ := a.scheduled envA
    obtain ⟨outB, runB, _, _⟩ := b.scheduled envB
    rw [← whole_events_public a b same] at runB
    exact ⟨outA, outB, wholeEvents a.cpu, (wholeEvents a.cpu).length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

end ed25519_scalar_reduce
end Crypto.Ed25519.ScalarReduce.ARM64

#print axioms Crypto.Ed25519.ScalarReduce.ARM64.ed25519_scalar_reduce.equal
