import Proofs.X25519.ARM64PublicBoundary
import Proofs.X25519.ARM64StepBound
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => callScope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := fun {base} c env events out => LinkedSchedule base env 0 c.cpu events out
  costed := fun {base} c env _ events out units =>
    LinkedSchedule base env 0 c.cpu events out ∧ units = events.length
  samePublic := Invocation.publiclyAgrees

private theorem complete : specification.Complete := by
  intro base call env
  obtain ⟨serial, native⟩ := native_result call.toCaller
  obtain ⟨events, linked, bound⟩ := native.bounded.ran
  obtain ⟨out, schedule, result, accesses⟩ := scheduled_from_native call env native linked
  exact ⟨out, events, schedule, bound, result,
    fun e seen a selected => (List.mem_singleton.mp selected).symm ▸ accesses e seen⟩

private theorem timing : specification.Timing := by
  intro base a b envA envB same _
  obtain ⟨_, left⟩ := native_result a.toCaller
  obtain ⟨_, right⟩ := native_result b.toCaller
  obtain ⟨events, traceA, traceB⟩ := NativeResult.paired a b left right same
  obtain ⟨outA, scheduleA, _, _⟩ := scheduled_from_native a envA left traceA
  obtain ⟨outB, scheduleB, _, _⟩ := scheduled_from_native b envB right traceB
  exact ⟨outA, outB, events, events.length, ⟨scheduleA, rfl⟩, ⟨scheduleB, rfl⟩⟩

namespace x25519

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ => ()) (fun run => run.1)

end x25519

end Crypto.X25519.Ladder.ARM64
