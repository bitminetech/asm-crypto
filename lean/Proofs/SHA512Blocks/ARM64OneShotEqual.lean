import Proofs.SHA512Blocks.ARM64OrdinaryUniform

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.ARM64.Imported (InstructionObservation observedAccessEvent)
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedSchedule)

def oneShotSpecification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.env
  Profile := fun _ => Unit
  scope := fun call => call.memory.scope
  accesses event := [observedAccessEvent event]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := OrdinaryResult
  stepBound := fun call => 16000 * (call.message.bytes.size / 128) + 35200
  scheduled := fun call env events out => LinkedSchedule env 0 call.view events out
  costed := fun call env _ events out units => LinkedSchedule env 0 call.view events out ∧ units = events.length
  samePublic := Invocation.PubliclyAgrees

private theorem complete : oneShotSpecification.Complete := by
  intro base call env
  have same : call.PubliclyAgrees call := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨events, native, _, bound⟩ := ordinaryWrapper_uniform call call same
  obtain ⟨out, scheduled, result⟩ := ordinaryScheduled call env native
  refine ⟨out, events, scheduled, bound, result, ?_⟩
  intro event present access member
  exact (List.mem_singleton.mp member).symm ▸ native.borrowed_accesses call.scoped event present

private theorem timing : oneShotSpecification.Timing := by
  intro base a b envA envB same _
  obtain ⟨events, traceA, traceB, _⟩ := ordinaryWrapper_uniform a b same
  obtain ⟨outA, runA, _⟩ := ordinaryScheduled a envA traceA
  obtain ⟨outB, runB, _⟩ := ordinaryScheduled b envB traceB
  exact ⟨outA, outB, events, events.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

namespace sha512

def requirements : Stateless.Requirements := oneShotSpecification.requirements

theorem equal : Stateless.Equal requirements :=
  oneShotSpecification.equal complete timing (fun _ => ()) (fun h => h.1)

end sha512

end Crypto.SHA512Blocks.ARM64.Caller
