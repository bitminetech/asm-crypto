import Proofs.BlsAggregate.RISCVScheduled
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsAggregate.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access memoryEvent)
open Crypto.HMACSHA256 (BorrowedNative)

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scopeAt base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := ScheduledResult
  stepBound := fun c => instructionBound c.cpu
  scheduled := SailExecution
  costed := fun c env profile events out cost =>
    SailExecution c env events out ∧ cost = (events.map profile).sum
  samePublic := fun a b => SamePublic a.cpu b.cpu


def requirements : Stateless.Requirements := specification.requirements

namespace bls_aggregate

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun execution => execution.1)
  · intro base c env
    obtain ⟨events, out, _, count, run, _, result, _, owned, _⟩ := scheduled_pair c c env env ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
    refine ⟨out, events, run, count, result, ?_⟩
    intro e he a ha
    obtain ⟨access, hit, rfl⟩ := List.mem_map.mp ha
    exact owned e he access hit
  · intro base a b envA envB same profile
    obtain ⟨events, outA, outB, _, left, right, _⟩ := scheduled_pair a b envA envB same
    exact ⟨outA, outB, events, (events.map profile).sum, ⟨left, rfl⟩, ⟨right, rfl⟩⟩

#print axioms equal

end bls_aggregate
end Crypto.BlsAggregate.RISCV64
