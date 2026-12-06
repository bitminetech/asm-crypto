import Proofs.AES128GCMAD.RISCVBudget
import Proofs.AES128GCMAD.RISCVPublicExecution
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.RISCV64 (Addr CPU Access memoryEvent)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.AES128GCMAE.RISCV64 (SailPath)

def specification : BorrowedNative where
  State := Machine × CPU
  Event := List Access
  Call := Invocation
  Environment := Environment
  Profile := fun _ => Unit
  scope := fun {_} call => call.scope
  accesses group := group.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.allowed
  result := fun {_} call out => Result call out.2 out.1
  stepBound := fun {_} call => budget call
  scheduled := fun {_} call env events out =>
    SailPath env.schedule 0 call.machine call.cpu events out.1 out.2
  costed := fun {_} call env _ events out cost =>
    SailPath env.schedule 0 call.machine call.cpu events out.1 out.2 ∧ cost = events.length
  samePublic := fun {_} a b => SamePublic a b

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨events, out, final, actual, correct, rights, observed⟩ := execute_scheduled call env
    refine ⟨⟨final, out⟩, events, actual, observed.bounded, correct, ?_⟩
    intro group covered access hit
    obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp hit
    exact rights group covered entry inside
  · intro base a b envA envB same _
    obtain ⟨eventsA, outA, finalA, runA, _, _, traceA⟩ := execute_scheduled a envA
    obtain ⟨eventsB, outB, finalB, runB, _, _, traceB⟩ := execute_scheduled b envB
    rw [← invocation_trace_public same traceA traceB] at runB
    exact ⟨⟨finalA, outA⟩, ⟨finalB, outB⟩, eventsA, eventsA.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩
  · intro base call env profile events out cost ran
    exact ran.1

#print axioms equal

end Crypto.AES128GCMAD.RISCV64

namespace Crypto.AES128GCMAD.RISCV64.aes128_gcm_ad

abbrev requirements := Crypto.AES128GCMAD.RISCV64.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements := Crypto.AES128GCMAD.RISCV64.equal

end Crypto.AES128GCMAD.RISCV64.aes128_gcm_ad
