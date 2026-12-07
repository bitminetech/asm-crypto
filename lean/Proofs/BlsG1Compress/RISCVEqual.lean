import Proofs.BlsG1Compress.RISCVSchedule
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsG1Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access memoryEvent)
open Crypto.HMACSHA256 (BorrowedNative)

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env tick s := env.event tick s
  permittedEnvironment env tick s := env.permitted tick s
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := fun _ env events out => SailExecution env events out
  costed := fun _ env _ events out cost => SailExecution env events out ∧ cost = events.length
  samePublic := fun a b => SamePublic a.cpu b.cpu

namespace bls_g1_compress

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun p => p.1)
  · intro base c env
    obtain ⟨e, _, _, _, _, _, _, _, _, run, _⟩ := complete_pair c c ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨out, native, result⟩ := realize c env run
    refine ⟨out, e.all, native, run.bound, result, ?_⟩
    intro observed hit access present
    obtain ⟨a, found, rfl⟩ := List.mem_map.mp present
    exact run.borrowed observed hit a found
  · intro base a b envA envB same _
    obtain ⟨e, f, _, _, _, _, _, _, trace, left, right⟩ := complete_pair a b same
    obtain ⟨outA, nativeA, _⟩ := realize a envA left
    obtain ⟨outB, nativeB, _⟩ := realize b envB right
    rw [← trace] at nativeB
    exact ⟨outA, outB, e.all, e.all.length, ⟨nativeA, rfl⟩, ⟨nativeB, rfl⟩⟩

#print axioms equal

end bls_g1_compress
end Crypto.BlsG1Compress.RISCV64
