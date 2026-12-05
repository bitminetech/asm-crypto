import Proofs.BlsFp12Frobenius.ARMTrace

namespace Crypto.BlsFp12Frobenius.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => parameters base c.1.cpu
  accesses event := [observedAccessEvent event]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := fun c => ScheduledResult c.1
  stepBound := fun _ => stepsBound
  scheduled := fun {base} c env events out => LinkedSchedule base env 0 c.1.cpu events out
  costed := fun {base} c env _ events out cost => LinkedSchedule base env 0 c.1.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.1.cpu b.1.cpu

namespace bls_fp12_frobenius

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨out, events, schedule, result, bound, _, access⟩ := scheduled_equal c env
    exact ⟨out, events, schedule, bound.le, result,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ access e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, e, scheduleA, _, _, traceA, _⟩ := scheduled_equal a envA
    obtain ⟨outB, f, scheduleB, _, _, traceB, _⟩ := scheduled_equal b envB
    rw [← transcript_public a.1 b.1 same traceA traceB] at scheduleB
    exact ⟨outA, outB, e, e.length, ⟨scheduleA, rfl⟩, ⟨scheduleB, rfl⟩⟩

#print axioms equal

end bls_fp12_frobenius
end Crypto.BlsFp12Frobenius.ARM64
