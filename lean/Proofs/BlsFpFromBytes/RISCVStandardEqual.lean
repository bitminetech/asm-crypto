import Proofs.BlsFpFromBytes.RISCVStandardTrace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFpFromBytes.StandardRISCV64

open Crypto.BlsFpFromBytes.Standard
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.Poly1305.RISCV64 (Op PublicFlow publicPath public_path observations execute)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.BlsFpMul.RISCV64.StandardCall (SerialResult)


def stepBound : Nat := transfer.length + Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.length + (tail 0).length

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem run_accept {base : Addr} (c : Invocation base) (valid : c.valid) (env : c.Environment) :
    ∃ out a b d, Path c a b d ∧
      let seen := a ++ b ++ d
      SailExecution c env seen out ∧ seen.length ≤ stepBound ∧ Result c out.1 ∧
      ∀ e ∈ seen, ∀ access ∈ e, CallAccess (scope base c.cpu) (memoryEvent access) := by
  have ready := call_ready c valid
  obtain ⟨w, returned⟩ := ready.native_mul
  obtain ⟨a, b, d, path⟩ := accept_replay c valid ready w returned
  obtain ⟨out, native, agrees⟩ := path.scheduled env
  have bound : (a ++ b ++ d).length ≤ stepBound := by
    simp only [List.length_append, path.wrapper.event_count, path.inner.event_count, path.tail.event_count, stepBound, Nat.le_refl]
  exact ⟨out, a, b, d, path, native, bound, accept_result c valid ready path returned agrees, path.allowed⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem run_reject {base : Addr} (c : Invocation base) (invalid : ¬c.valid) (env : c.Environment) :
    ∃ out events,
      Crypto.Poly1305.RISCV64.Replay riscvInstructions base c.cpu rejectProgram events (rejection c.cpu) ∧
      SailExecution c env events out ∧ events.length ≤ stepBound ∧ Result c out.1 ∧
      ∀ e ∈ events, ∀ access ∈ e, CallAccess (scope base c.cpu) (memoryEvent access) := by
  obtain ⟨out, events, path, native, agrees, allowed⟩ := scheduled_reject c invalid env
  have bound : events.length ≤ stepBound := by
    rw [path.event_count]
    decide +kernel
  exact ⟨out, events, path, native, bound, reject_result c invalid path agrees, allowed⟩

def specification : BorrowedNative where
  State := EndState
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env tick s := env.event tick s.1
  permittedEnvironment env tick s := env.permitted tick s.1
  result := fun c out => Result c out.1
  stepBound := fun _ => stepBound
  scheduled := SailExecution
  costed := fun c env profile seen out cost => SailExecution c env seen out ∧ cost = (seen.map profile).sum
  samePublic := SamePublic

namespace bls_fp_from_bytes_standard

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)

  · intro base c env
    by_cases valid : c.valid
    · obtain ⟨out, a, b, d, _, native, bound, result, allowed⟩ := run_accept c valid env
      refine ⟨out, a ++ b ++ d, native, bound, result, ?_⟩
      intro e seen access member
      obtain ⟨actual, real, rfl⟩ := List.mem_map.mp member
      exact allowed e seen actual real
    · obtain ⟨out, events, _, native, bound, result, allowed⟩ := run_reject c valid env
      refine ⟨out, events, native, bound, result, ?_⟩
      intro e seen access member
      obtain ⟨actual, real, rfl⟩ := List.mem_map.mp member
      exact allowed e seen actual real
  · intro base a b envA envB same profile
    by_cases hA : a.valid
    · have hB := (public_valid same).mp hA
      obtain ⟨outA, a₀, a₁, a₂, left, nativeA, _, _, _⟩ := run_accept a hA envA
      obtain ⟨outB, b₀, b₁, b₂, right, nativeB, _, _, _⟩ := run_accept b hB envB
      rw [← public_accept same hA hB left right] at nativeB
      exact ⟨outA, outB, _, _, ⟨nativeA, rfl⟩, ⟨nativeB, rfl⟩⟩
    · have hB : ¬b.valid := fun right => hA ((public_valid same).mpr right)
      obtain ⟨outA, eventsA, left, nativeA, _, _, _⟩ := run_reject a hA envA
      obtain ⟨outB, eventsB, right, nativeB, _, _, _⟩ := run_reject b hB envB
      rw [← public_reject same hA hB left right] at nativeB
      exact ⟨outA, outB, _, _, ⟨nativeA, rfl⟩, ⟨nativeB, rfl⟩⟩

#print axioms equal

end bls_fp_from_bytes_standard
end Crypto.BlsFpFromBytes.StandardRISCV64
