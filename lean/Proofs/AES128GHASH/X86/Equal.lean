import Proofs.AES128GHASH.X86.ScheduledCall
import Proofs.AES128GHASH.X86.PublicCall
import Proofs.HMACSHA256.BorrowedNative

namespace AES128GHASH.X86_64

open X86
open Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess)
open Crypto.HMACSHA256 (BorrowedNative)

def ghashSpecification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := fun {base} c => Environment (callScope base c.cpu)
  Profile := fun _ => Unit
  scope := fun {base} c => callScope base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess e := e.event
  permittedEnvironment e tick s := e.permitted tick s
  result c out := Result c out
  stepBound c := (callCode (count c.cpu).toNat).length
  scheduled := fun {base} c e events out => ScheduledExecution base c.authority e 0 c.cpu events out
  costed := fun {base} c e _ events out cost =>
    ScheduledExecution base c.authority e 0 c.cpu events out ∧ cost = events.length
  samePublic c d := PublicArguments c.cpu d.cpu

end AES128GHASH.X86_64

namespace Crypto.AES128CTR.X86_64.aes128_ghash

open AES128GHASH.X86_64
open Crypto.Baseline

def requirements : Stateless.Requirements := ghashSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine ghashSpecification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, exec, budget, correct, safe, _⟩ := scheduled_call call env
    refine ⟨out, events, exec, budget.le, correct, ?_⟩
    intro event seen hit member
    rcases List.mem_singleton.mp member with rfl
    exact safe event seen
  · intro base l r envL envR same _
    obtain ⟨outL, eventsL, execL, _, _, _, pathL⟩ := scheduled_call l envL
    obtain ⟨outR, eventsR, execR, _, _, _, pathR⟩ := scheduled_call r envR
    have trace := call_public l r same pathL pathR
    rw [← trace] at execR
    exact ⟨outL, outR, eventsL, eventsL.length, ⟨execL, rfl⟩, ⟨execR, rfl⟩⟩
  · intro base call env profile events out cost actual
    exact actual.1

#print axioms equal
end Crypto.AES128CTR.X86_64.aes128_ghash
