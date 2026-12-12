import Proofs.Ed25519PublicKey.RISCV64QualifiedPaired
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.PublicKey.RISCV64.Qualified

open Crypto.RISCV64 (Addr CPU Access memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := fun {base} c => Environment (scope base c.cpu)
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := Result
  stepBound _ := bound
  scheduled c env events out := ∃ next, Stage c env 0 events next out
  costed c env latency events out cost :=
    (∃ next, Stage c env 0 events next out) ∧ cost = (events.map latency).sum
  samePublic := SamePublic

namespace crypto_ed25519_public_key

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) ?_
  · intro base c env
    obtain ⟨next, out, events, count, run, related, system, permitted, result⟩ := c.physicalResult env 0
    refine ⟨out, events, ⟨next, run, related, system, permitted⟩, count, result, ?_⟩
    intro e present a accessed
    obtain ⟨native, found, rfl⟩ := List.mem_map.mp (show a ∈ e.map memoryEvent from accessed)
    exact permitted e present native found
  · intro base a b envA envB same latency
    obtain ⟨m, n, outA, outB, events, left, right⟩ := physicalPaired same envA envB 0
    exact ⟨outA, outB, events, (events.map latency).sum, ⟨⟨m, left⟩, rfl⟩, ⟨⟨n, right⟩, rfl⟩⟩
  · intro base c env latency events out cost h
    exact h.1

end crypto_ed25519_public_key

#print axioms Call.physicalResult
#print axioms physicalPaired
#print axioms crypto_ed25519_public_key.equal

end Crypto.Ed25519.PublicKey.RISCV64.Qualified
