import Proofs.BlsFp2SignBit.ARMStandardTrace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp2SignBit.ARM64.StandardCall

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scope base c.cpu
  accesses event := [observedAccessEvent event]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound := fun _ => stepBound
  scheduled := fun {base} c env seen out => LinkedSchedule (imageAt base) env 0 c.cpu seen out
  costed := fun {base} c env profile seen out cost =>
    LinkedSchedule (imageAt base) env 0 c.cpu seen out ∧ cost = (seen.map profile).sum
  samePublic := SamePublic

namespace bls_fp2_sign_bit

def requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨a, b, d, e, f, h, mid, last, out, _, scheduled, bounded, result, allowed⟩ := run_checked c env
    exact ⟨out, observations a b d e f h, scheduled, bounded, result,
      fun event seen access present => (List.mem_singleton.mp present).symm ▸ allowed event seen⟩
  · intro base a b envA envB same profile
    obtain ⟨a₁, b₁, d₁, e₁, f₁, h₁, _, _, outA, pA, runA, _, _, _⟩ := run_checked a envA
    obtain ⟨_, _, _, _, _, _, _, _, outB, pB, runB, _, _, _⟩ := run_checked b envB
    rw [← traces_equal same pA pB] at runB
    exact ⟨outA, outB, observations a₁ b₁ d₁ e₁ f₁ h₁, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end bls_fp2_sign_bit
end Crypto.BlsFp2SignBit.ARM64.StandardCall
