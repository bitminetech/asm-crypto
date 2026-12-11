import Proofs.Ed25519PointMul.X86Paired
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.PointMul.X86_64
open Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess)
open Crypto.HMACSHA256 (BorrowedNative)

def specification : BorrowedNative where
  State := X86.Cpu
  Event := Event
  Call := Call
  Environment := fun {base} c => Environment (borrow base c.cpu)
  Profile := fun _ => Event → Nat
  scope := fun {base} c => borrow base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := SerialResult
  stepBound := fun _ => 878691
  scheduled := fun {base} c env events out => ScheduledPath base c.auth env 0 c.cpu events out
  costed := fun {base} c env profile events out cost =>
    ScheduledPath base c.auth env 0 c.cpu events out ∧ cost = (events.map profile).sum
  samePublic := SamePublic

namespace crypto_ed25519_point_mul

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) ?_
  · intro base c env
    obtain ⟨out, events, run, count, value, grants⟩ := actualResult c env
    exact ⟨out, events, run, count, value, fun e seen a ha => (List.mem_singleton.mp ha).symm ▸ grants e seen⟩
  · intro base c d envC envD same profile
    obtain ⟨outC, outD, events, runC, runD⟩ := actualPaired same envC envD
    exact ⟨outC, outD, events, (events.map profile).sum, ⟨runC, rfl⟩, ⟨runD, rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal

end crypto_ed25519_point_mul
end Crypto.Ed25519.PointMul.X86_64
