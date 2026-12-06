import Proofs.KzgBlobToPoly.ARMLoopTrace

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scope base c.cpu c.n
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound := fun c => 264 * c.n + 21
  scheduled := fun {base} c env seen out => LinkedSchedule (imageAt base) env 0 c.cpu seen out
  costed := fun {base} c env profile seen out cost =>
    LinkedSchedule (imageAt base) env 0 c.cpu seen out ∧ cost = (seen.map profile).sum
  samePublic := SamePublic

namespace kzg_blob_to_poly

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨out, events, ran, budget, result, allowed⟩ := scheduled c env
    exact ⟨out, events, ran, budget, result,
      fun item hit access member => (List.mem_singleton.mp member).symm ▸ allowed item hit⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, outB, events, runA, runB⟩ := paired same envA envB
    exact ⟨outA, outB, events, (events.map profile).sum, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

end kzg_blob_to_poly

end Crypto.Kzg.BlobToPoly.ARM64
