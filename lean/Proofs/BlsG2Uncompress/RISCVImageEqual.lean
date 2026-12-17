import Proofs.BlsG2Uncompress.RISCVAmbientResult

namespace Crypto.BlsG2Uncompress.RISCV64.image

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access memoryEvent)
open Crypto.HMACSHA256 (BorrowedNative)

def imageSpecification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := ImageResult
  stepBound := fun _ => instructionBound
  scheduled := SailExecution
  costed := fun c env profile events out cost =>
    SailExecution c env events out ∧ cost = (events.map profile).sum
  samePublic := fun a b => PairedInput a.cpu b.cpu


def requirements : Stateless.Requirements := imageSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine imageSpecification.equal ?_ ?_ (fun _ _ => 1) (fun execution => execution.1)
  · intro base c env
    obtain ⟨events, out, _, count, run, _, result, _, owned, _⟩ := ambient_pair c c env env (.refl _)
    refine ⟨out, events, run, count, result, ?_⟩
    intro e he a ha
    obtain ⟨access, hit, rfl⟩ := List.mem_map.mp ha
    exact owned e he access hit
  · intro base a b envA envB same profile
    obtain ⟨events, outA, outB, _, left, right, _⟩ := ambient_pair a b envA envB same
    exact ⟨outA, outB, events, (events.map profile).sum, ⟨left, rfl⟩, ⟨right, rfl⟩⟩

#print axioms equal
end Crypto.BlsG2Uncompress.RISCV64.image
