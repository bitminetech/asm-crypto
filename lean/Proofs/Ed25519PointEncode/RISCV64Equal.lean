import Proofs.Ed25519PointEncode.RISCV64Paired
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.PointEncode.RISCV64

open Crypto.RISCV64 (CPU Access memoryEvent)
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => borrow base c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := ReferenceResult
  stepBound := fun _ => instructionBound
  scheduled := Scheduled
  costed := fun c env profile events out cost =>
    Scheduled c env events out ∧ cost = (events.map profile).sum
  samePublic c d := SamePublic c.toInvocation d.toInvocation

namespace crypto_ed25519_point_encode

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) ?_
  · intro base c env
    obtain ⟨out, events, run, count, value, grants⟩ := actual_reference c env
    refine ⟨out, events, run, count, value, ?_⟩
    intro e seen access member
    obtain ⟨a, present, rfl⟩ := List.mem_map.mp member
    exact grants e seen a present
  · intro base c d envC envD same profile
    obtain ⟨outC, outD, events, runC, runD⟩ := actualPaired same envC envD
    exact ⟨outC, outD, events, (events.map profile).sum, ⟨runC, rfl⟩, ⟨runD, rfl⟩⟩
  · intro base c env profile events out cost h
    exact h.1

end crypto_ed25519_point_encode
end Crypto.Ed25519.PointEncode.RISCV64
