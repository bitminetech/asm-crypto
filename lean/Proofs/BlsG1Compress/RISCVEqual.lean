import Proofs.BlsG1Compress.RISCVAmbientSchedule
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsG1Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access memoryEvent)
open Crypto.HMACSHA256 (BorrowedNative)

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Caller
  Environment := Caller.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env tick s := env.event tick s
  permittedEnvironment env tick s := env.permitted tick s
  result := AmbientResult
  stepBound := fun _ => instructionBound
  scheduled := fun _ env events out => Scheduled env events out
  costed := fun _ env profile events out cost => Scheduled env events out ∧ cost = (events.map profile).sum
  samePublic := fun a b => SamePublic a.cpu b.cpu

namespace bls_g1_compress

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun p => p.1)
  · intro base c env
    obtain ⟨e, _, _, _, _, _, _, _, _, run, _⟩ := complete_pair (clip c) (clip c) ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨out, native, result⟩ := realize_ambient c env run
    refine ⟨out, e.all, native, run.bound, result, ?_⟩
    intro observed hit access present
    obtain ⟨a, found, rfl⟩ := List.mem_map.mp present
    exact run.borrowed observed hit a found
  · intro base a b envA envB same profile
    obtain ⟨e, f, _, _, _, _, _, _, trace, left, right⟩ := complete_pair (clip a) (clip b) ⟨same.stack, same.input, same.output, same.returnAddress⟩
    obtain ⟨outA, nativeA, _⟩ := realize_ambient a envA left
    obtain ⟨outB, nativeB, _⟩ := realize_ambient b envB right
    rw [← trace] at nativeB
    exact ⟨outA, outB, e.all, (e.all.map profile).sum, ⟨nativeA, rfl⟩, ⟨nativeB, rfl⟩⟩

#print axioms equal

end bls_g1_compress
end Crypto.BlsG1Compress.RISCV64
