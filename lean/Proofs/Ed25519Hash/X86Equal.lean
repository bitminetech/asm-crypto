import Proofs.Ed25519Hash.X86Scheduling
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.HMACSHA256 (BorrowedNative)

def specification (profile : LinkProfile) : BorrowedNative where
  State := Cpu
  Event := Event
  Call := NativeCall profile
  Environment := NativeCall.env
  Profile := fun _ => Event → Nat
  scope := NativeCall.scope
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := ScheduledResult
  stepBound c := 13000 * c.message.bytes.size + 930000
  scheduled := fun {base} c env events out => Schedule profile base c.physical env 0 c.cpu events out
  costed := fun {base} c env latency events out cost =>
    Schedule profile base c.physical env 0 c.cpu events out ∧ cost = (events.map latency).sum
  samePublic := SamePublic

namespace ed25519_hash

def requirements (profile : LinkProfile) : Stateless.Requirements := (specification profile).requirements

theorem equal (profile : LinkProfile) : Stateless.Equal (requirements profile) := by
  refine (specification profile).equal ?_ ?_ (fun _ _ => 1) (fun claim => claim.1)
  · intro base c env
    have publicSelf : SamePublic c c := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨events, out, _, ran, _, result, _, bounds, cost⟩ :=
      hash_scheduled_matched c c publicSelf env env 0 0
    exact ⟨out, events, ran, cost, result, fun e seen a haveAccess =>
      (List.mem_singleton.mp haveAccess).symm ▸ (bounds e seen).1⟩
  · intro base a b envA envB same latency
    obtain ⟨events, outA, outB, runA, runB, _, _, _, _⟩ :=
      hash_scheduled_matched a b same envA envB 0 0
    exact ⟨outA, outB, events, (events.map latency).sum, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

end ed25519_hash
end Crypto.Ed25519.Hash.X86_64
