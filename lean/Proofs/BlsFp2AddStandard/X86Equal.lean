import Proofs.BlsFp2AddStandard.X86Ambient
import Proofs.BlsFp2AddStandard.X86Trace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp2AddStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)

def specification (sha : Bool) : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call sha
  Environment := Call.Environment
  Profile := fun _ => Event → Nat
  scope := fun {base} c => scope sha base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := VerifiedResult
  stepBound := fun _ => stepCount
  scheduled := fun {base} c env events out => LinkedSchedule (family sha base) c.authority env 0 c.cpu events out
  costed := fun {base} c env profile events out cost =>
    LinkedSchedule (family sha base) c.authority env 0 c.cpu events out ∧ cost = (events.map profile).sum
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_fp2_add

def requirements (sha : Bool) : Stateless.Requirements := (specification sha).requirements

theorem equal (sha : Bool) : Stateless.Equal (requirements sha) := by
  refine (specification sha).equal ?_ ?_ (fun _ _ => 1) (fun costed => costed.1)
  · intro base call env
    obtain ⟨head, low, middle, high, tail, complete⟩ := build_run call
    obtain ⟨out, scheduled, held, access⟩ := complete.schedule env
    exact ⟨_, events call head low middle high tail, scheduled, Nat.le_of_eq complete.event_count,
      complete.verified_result out held, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ access e he⟩
  · intro base a b envA envB same profile
    obtain ⟨ha, la, ma, ua, ta, routeA⟩ := build_run a
    obtain ⟨hb, lb, mb, ub, tb, routeB⟩ := build_run b
    obtain ⟨outA, scheduleA, _, _⟩ := routeA.schedule envA
    obtain ⟨outB, scheduleB, _, _⟩ := routeB.schedule envB
    have trace : events a ha la ma ua ta = events b hb lb mb ub tb := paired routeA routeB same
    rw [← trace] at scheduleB
    exact ⟨_, _, events a ha la ma ua ta, _, ⟨scheduleA, rfl⟩, ⟨scheduleB, rfl⟩⟩

#print axioms equal

end bls_fp2_add
end Crypto.BlsFp2AddStandard.X86_64
