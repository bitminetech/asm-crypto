import Proofs.BlsFp2MulFpStandard.X86Ambient
import Proofs.BlsFp2MulFpStandard.X86Trace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp2MulFpStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.X86_64.Linked (LinkedSchedule LinkedReplay)
open Crypto.HMACSHA256 (BorrowedNative)

def Executed {sha : Bool} {base : Val} (c : Call sha base) (env : c.Environment)
    (events : List Event) (out : Cpu) : Prop :=
  LinkedSchedule (family sha base) c.authority env 0 c.cpu events out ∧
    ∃ serial, LinkedReplay (family sha base) c.authority c.cpu events serial ∧
      ∀ p, ¬ (scope sha base c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p

theorem Run.serial {sha : Bool} {base : Val} {c : Call sha base} {head low middle high tail : List Event}
    (r : Run c head low middle high tail) :
    LinkedReplay (family sha base) c.authority c.cpu (events c head low middle high tail) (native sha base c.cpu) ∧
      ∀ p, ¬ (scope sha base c.cpu).exclusive p → (native sha base c.cpu).mem.read p = c.cpu.mem.read p := by
  have replay := r.before_tail.append r.tail
  exact ⟨weaken replay (clipped_subset c), fun p outside => replay.keeps_unwritable p (fun h => outside h.2)⟩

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
  stepBound := fun _ => stepCount sha
  scheduled := Executed
  costed := fun {base} c env profile events out cost =>
    Executed c env events out ∧ cost = (events.map profile).sum
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_fp2_mul_fp

def requirements (sha : Bool) : Stateless.Requirements := (specification sha).requirements

theorem equal (sha : Bool) : Stateless.Equal (requirements sha) := by
  refine (specification sha).equal ?_ ?_ (fun _ _ => 1) (fun costed => costed.1)
  · intro base call env
    obtain ⟨head, low, middle, high, tail, complete⟩ := build_run call
    obtain ⟨out, scheduled, held, access⟩ := complete.schedule env
    exact ⟨_, events call head low middle high tail, ⟨scheduled, _, complete.serial⟩, Nat.le_of_eq complete.event_count,
      complete.verified_result out held, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ access e he⟩
  · intro base a b envA envB same profile
    obtain ⟨ha, la, ma, ua, ta, routeA⟩ := build_run a
    obtain ⟨hb, lb, mb, ub, tb, routeB⟩ := build_run b
    obtain ⟨outA, scheduleA, _, _⟩ := routeA.schedule envA
    obtain ⟨outB, scheduleB, _, _⟩ := routeB.schedule envB
    have trace : events a ha la ma ua ta = events b hb lb mb ub tb := paired routeA routeB same
    have serialB := routeB.serial
    rw [← trace] at scheduleB serialB
    exact ⟨_, _, events a ha la ma ua ta, _, ⟨⟨scheduleA, _, routeA.serial⟩, rfl⟩,
      ⟨⟨scheduleB, _, serialB⟩, rfl⟩⟩

#print axioms equal

end bls_fp2_mul_fp

theorem bls_fp2_mul_fp.baseline : Stateless.Equal (bls_fp2_mul_fp.requirements false) := bls_fp2_mul_fp.equal false

theorem bls_fp2_mul_fp.accelerated : Stateless.Equal (bls_fp2_mul_fp.requirements true) := bls_fp2_mul_fp.equal true

end Crypto.BlsFp2MulFpStandard.X86_64
