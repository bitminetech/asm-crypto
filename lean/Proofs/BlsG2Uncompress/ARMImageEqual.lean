import Proofs.BlsG2Uncompress.ARMAmbientEqual
import Proofs.BlsG2Uncompress.ARMImageLiterals

namespace Crypto.BlsG2Uncompress.ARM64
open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.ARM64.Linked (LinkedSchedule)

def ImageInvocation.Environment {base : Address} (c : ImageInvocation base) :=
  BorrowEnvironment (scope base c.cpu) (fun _ => True)

def imageSpecification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := ImageInvocation
  Environment := ImageInvocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick c := env.accesses tick c trivial
  result := fun c out => AmbientResult c.toAmbient out
  stepBound := fun _ => pairedBound
  scheduled := fun {base} c env events out => LinkedSchedule (imageAt base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ cost = events.length
  samePublic := fun a b => SamePublic a.cpu b.cpu

namespace image

def requirements : Stateless.Requirements := imageSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine imageSpecification.equal ?_ ?_ (fun _ => ()) (fun path => path.1)
  · intro base c env
    obtain ⟨out, _, events, bound, run, _, result, _, access, _⟩ :=
      ambient_pair c.toAmbient c.toAmbient env env ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨out, events, run, bound, result,
      fun event hit accessArg member => (List.mem_singleton.mp member).symm ▸ access event hit⟩
  · intro base a b envA envB same _
    obtain ⟨outA, outB, events, _, runA, runB, _, _, _, _⟩ :=
      ambient_pair a.toAmbient b.toAmbient envA envB same
    exact ⟨outA, outB, events, events.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal
end image
end Crypto.BlsG2Uncompress.ARM64
