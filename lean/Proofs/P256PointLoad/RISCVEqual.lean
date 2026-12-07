import Proofs.P256PointLoad.RISCVPaired
import Proofs.P256PointLoad.RISCVScheduled
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access memoryEvent)
open Crypto.HMACSHA256 (BorrowedNative)

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := SailEnvironment
  Profile := fun _ => Unit
  scope := fun {base} c => borrowScope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick cpu := env.permitted tick cpu
  result := Result
  stepBound _ := 2700
  scheduled := fun _ env events out => SailExecution env events out
  costed := fun _ env _ events out cost => SailExecution env events out ∧ cost = events.length
  samePublic := SamePublic

namespace p256_point_load

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨events, _, _, run, _, result, _, limit⟩ := paired (a := c) (b := c) ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨actual, ret, proved, borrowed⟩ := realize c env run result
    exact ⟨actual, events, ret, limit, proved, borrowed⟩
  · intro base a b envA envB same _
    obtain ⟨events, _, _, left, right, valueA, valueB, _⟩ := paired same
    obtain ⟨outA, runA, _, _⟩ := realize a envA left valueA
    obtain ⟨outB, runB, _, _⟩ := realize b envB right valueB
    exact ⟨outA, outB, events, events.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩
  · intro base c env profile events out cost execution
    exact execution.1

#print axioms equal

end p256_point_load

end Crypto.P256.PointLoad.RISCV64
