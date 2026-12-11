import Proofs.Ed25519PointEncode.X86Paired
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.PointEncode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.HMACSHA256 (BorrowedNative)

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Event → Nat
  scope := fun {base} c => borrow base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := ReferenceResult
  stepBound := fun _ => instructionBound
  scheduled := fun {base} c env events out => ScheduledPath base c.auth env 0 c.cpu events out
  costed := fun {base} c env profile events out cost =>
    ScheduledPath base c.auth env 0 c.cpu events out ∧ cost = (events.map profile).sum
  samePublic c d := SamePublic c.toInvocation d.toInvocation

namespace crypto_ed25519_point_encode

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) ?_
  · intro base c env
    obtain ⟨out, events, run, count, value, grants⟩ := actual_reference c env
    exact ⟨out, events, run, count, value, fun e seen a member =>
      (List.mem_singleton.mp member).symm ▸ grants e seen⟩
  · intro base c d envC envD same profile
    obtain ⟨outC, outD, events, runC, runD⟩ := actualPaired same envC envD
    exact ⟨outC, outD, events, (events.map profile).sum, ⟨runC, rfl⟩, ⟨runD, rfl⟩⟩
  · intro base c env profile events out cost h
    exact h.1

end crypto_ed25519_point_encode
end Crypto.Ed25519.PointEncode.X86_64
