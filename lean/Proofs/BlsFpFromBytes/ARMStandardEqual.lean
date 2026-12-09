import Proofs.BlsFpFromBytes.ARMStandardSchedule
import Proofs.BlsFpFromBytes.ARMStandardTrace

namespace Crypto.BlsFpFromBytes.StandardARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)

set_option maxRecDepth 32500
set_option maxHeartbeats 5000000

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound := fun _ => stepBound
  scheduled := fun {base} c env seen out => LinkedSchedule (imageAt base) env 0 c.cpu seen out
  costed := fun {base} c env profile seen out cost =>
    LinkedSchedule (imageAt base) env 0 c.cpu seen out ∧ cost = (seen.map profile).sum
  samePublic := SamePublic

namespace bls_fp_from_bytes_standard

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    by_cases valid : c.valid
    · obtain ⟨out, a, b, d, e, _, ran, bound, result, allowed⟩ := run_accept c valid env
      exact ⟨out, _, ran, bound, result, fun item hit access member =>
        (List.mem_singleton.mp member).symm ▸ allowed item hit⟩
    · obtain ⟨out, a, b, _, ran, bound, result, allowed⟩ := run_reject c valid env
      exact ⟨out, _, ran, bound, result, fun item hit access member =>
        (List.mem_singleton.mp member).symm ▸ allowed item hit⟩
  · intro base a b envA envB same profile
    by_cases validA : a.valid
    · have validB := (public_valid same).mp validA
      obtain ⟨outA, a₀, a₁, a₂, a₃, left, runA, _, _, _⟩ := run_accept a validA envA
      obtain ⟨outB, b₀, b₁, b₂, b₃, right, runB, _, _, _⟩ := run_accept b validB envB
      rw [← public_accept same validA validB left right] at runB
      exact ⟨outA, outB, _, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩
    · have validB : ¬ b.valid := fun accepts => validA ((public_valid same).mpr accepts)
      obtain ⟨outA, a₀, a₁, left, runA, _, _, _⟩ := run_reject a validA envA
      obtain ⟨outB, b₀, b₁, right, runB, _, _, _⟩ := run_reject b validB envB
      rw [← public_reject same validA validB left right] at runB
      exact ⟨outA, outB, _, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end bls_fp_from_bytes_standard
end Crypto.BlsFpFromBytes.StandardARM64
