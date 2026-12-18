import Proofs.BlsSimpleSwu.ARMPlatform
import Proofs.BlsSimpleSwu.ARMScheduled

namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick c := env.accesses tick c trivial
  result := Result
  stepBound := fun _ => pairedBound
  scheduled := fun {base} c env events out => LinkedSchedule (imageAt base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ cost = events.length
  samePublic := fun a b => SamePublic a.cpu b.cpu

namespace bls_simple_swu

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun path => path.1)
  · intro base c env
    obtain ⟨_, _, events, limit, run, _, result, _⟩ := paired_serial c c ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨out, scheduled, checked, allowed⟩ := realize c env run result (path_platform run)
    exact ⟨out, events, scheduled, limit, checked,
      fun event hit access member => (List.mem_singleton.mp member).symm ▸ allowed event hit⟩
  · intro base a b envA envB same _
    obtain ⟨_, _, events, _, runA, runB, resultA, resultB⟩ := paired_serial a b same
    obtain ⟨outA, scheduledA, _, _⟩ := realize a envA runA resultA (path_platform runA)
    obtain ⟨outB, scheduledB, _, _⟩ := realize b envB runB resultB (path_platform runB)
    exact ⟨outA, outB, events, events.length, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩

#print axioms equal

end bls_simple_swu
end Crypto.BlsSimpleSwu.ARM64
