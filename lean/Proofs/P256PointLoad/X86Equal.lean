import Proofs.P256PointLoad.X86Paired
import Proofs.P256PointLoad.X86Scheduled
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.P256.PointLoad.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => borrowScope base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick cpu := env.permitted tick cpu
  result := Result
  stepBound _ := 2000
  scheduled := fun {base} c env events out => LinkedSchedule (family base) c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule (family base) c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic := SamePublic

namespace p256_point_load

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨events, _, _, run, _, result, _, limit⟩ := paired (a := c) (b := c) ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨actual, ret, proved, borrowed⟩ := realize c env run result
    exact ⟨actual, events, ret, limit, proved, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ borrowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨events, _, _, left, right, valueA, valueB, _⟩ := paired same
    obtain ⟨outA, runA, _, _⟩ := realize a envA left valueA
    obtain ⟨outB, runB, _, _⟩ := realize b envB right valueB
    exact ⟨outA, outB, events, events.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩
  · intro base c env profile events out cost execution
    exact execution.1

#print axioms equal

end p256_point_load

end Crypto.P256.PointLoad.X86_64
