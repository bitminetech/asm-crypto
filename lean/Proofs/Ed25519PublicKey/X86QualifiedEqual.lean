import Proofs.Ed25519PublicKey.X86QualifiedPaired
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.PublicKey.X86_64.Qualified

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess)
open Crypto.HMACSHA256 (BorrowedNative)

def specification (profile : LinkProfile) : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call profile
  Environment := fun {base} c => Environment (scope profile base c.cpu)
  Profile := fun _ => Event → Nat
  scope := fun {base} c => scope profile base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := Result
  stepBound _ := bound
  scheduled := fun {base} c env events out => Scheduled profile base c.auth env 0 c.cpu events out
  costed := fun {base} c env latency events out cost =>
    Scheduled profile base c.auth env 0 c.cpu events out ∧ cost = (events.map latency).sum
  samePublic := SamePublic

namespace crypto_ed25519_public_key

def requirements (profile : LinkProfile) : Stateless.Requirements := (specification profile).requirements

theorem equal (profile : LinkProfile) : Stateless.Equal (requirements profile) := by
  refine (specification profile).equal ?_ ?_ (fun _ _ => 1) ?_
  · intro base c env
    obtain ⟨out, events, count, run, value⟩ := c.physicalResult env 0
    exact ⟨out, events, run, count, value, fun e seen a member =>
      (List.mem_singleton.mp member).symm ▸ run.owns e seen⟩
  · intro base a b envA envB same latency
    obtain ⟨outA, outB, events, left, right⟩ := physicalPaired same envA envB 0
    exact ⟨outA, outB, events, (events.map latency).sum, ⟨left, rfl⟩, ⟨right, rfl⟩⟩
  · intro base c env latency events out cost claim
    exact claim.1

end crypto_ed25519_public_key

#print axioms Call.physicalResult
#print axioms physicalPaired
#print axioms crypto_ed25519_public_key.equal

end Crypto.Ed25519.PublicKey.X86_64.Qualified
