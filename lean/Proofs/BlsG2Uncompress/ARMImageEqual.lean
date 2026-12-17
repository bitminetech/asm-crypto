import Proofs.BlsG2Uncompress.ARMAmbientEqual
import Proofs.BlsG2Uncompress.ARMImageLiterals
import Proofs.KzgFrPow.ARMFPCR

namespace Crypto.BlsG2Uncompress.ARM64
open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)

def ImageInvocation.Environment {base : Address} (c : ImageInvocation base) :=
  BorrowEnvironment (scope base c.cpu) (fun _ => True)

def ImageSchedule {base : Address} (c : ImageInvocation base) (env : c.Environment)
    (events : List InstructionObservation) (out : State) : Prop :=
  LinkedSchedule (imageAt base) env 0 c.cpu events out ∧
    ∀ fpcr, FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
      ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩

theorem scheduled_fpcr {base : Address} (c : ImageInvocation base) (env : c.Environment)
    {events : List InstructionObservation} {out : State}
    (path : LinkedSchedule (imageAt base) env 0 c.cpu events out) (fpcr : BitVec 32) :
    FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
      ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩ :=
  lift_schedule path fpcr

#print axioms scheduled_fpcr
#print axioms Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR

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
  scheduled := fun {_} c env events out => ImageSchedule c env events out
  costed := fun {_} c env _ events out cost =>
    ImageSchedule c env events out ∧ cost = events.length
  samePublic := fun a b => SamePublic a.cpu b.cpu

namespace image

def requirements : Stateless.Requirements := imageSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine imageSpecification.equal ?_ ?_ (fun _ => ()) (fun path => path.1)
  · intro base c env
    obtain ⟨out, _, events, bound, run, _, result, _, access, _⟩ :=
      ambient_pair c.toAmbient c.toAmbient env env ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨out, events, ⟨run, scheduled_fpcr c env run⟩, bound, result,
      fun event hit accessArg member => (List.mem_singleton.mp member).symm ▸ access event hit⟩
  · intro base a b envA envB same _
    obtain ⟨outA, outB, events, _, runA, runB, _, _, _, _⟩ :=
      ambient_pair a.toAmbient b.toAmbient envA envB same
    exact ⟨outA, outB, events, events.length,
      ⟨⟨runA, scheduled_fpcr a envA runA⟩, rfl⟩, ⟨⟨runB, scheduled_fpcr b envB runB⟩, rfl⟩⟩

#print axioms equal
end image
end Crypto.BlsG2Uncompress.ARM64
