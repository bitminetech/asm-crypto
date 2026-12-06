import Proofs.AES128GCMAE.ARMRejectTiming
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.AES128GCMAE.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation observedAccessEvent)
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Reference (gcmRequired)

theorem accepted_timing {base : Addr} (a b : Invocation base) (same : SamePublic a b)
    (envA : a.Environment) (envB : b.Environment) (room : gcmRequired a.plaintext ≤ (entryCapacity a.cpu).toNat) :
    ∃ (events : List InstructionObservation) (outA outB : State),
      LinkedSchedule (imageAt base) envA 0 a.cpu events outA ∧ LinkedSchedule (imageAt base) envB 0 b.cpu events outB := by
  have spaceB : gcmRequired b.plaintext ≤ (entryCapacity b.cpu).toNat := by
    unfold gcmRequired at room ⊢
    rwa [← same.inputCount, ← same.capacity]
  obtain ⟨eventsA, _, nativeA, _, _, traceA⟩ := accepted_native a room
  obtain ⟨eventsB, _, nativeB, _, _, traceB⟩ := accepted_native b spaceB
  obtain ⟨outA, runA, _, _⟩ := nativeA.scheduled envA a.permissions 0 a.cpu rfl (fun _ _ => rfl)
  obtain ⟨outB, runB, _, _⟩ := nativeB.scheduled envB b.permissions 0 b.cpu rfl (fun _ _ => rfl)
  rw [← traceA.same_observations same traceB] at runB
  exact ⟨eventsA, outA, outB, runA, runB⟩

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {_} call => call.scope
  accesses event := [observedAccessEvent event]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := fun {_} call out => Result call out ∧ Crypto.AES128CTR.ARM64.RegisterFrame Crypto.AES128CTR.ARM64.platformReserved call.cpu out
  stepBound := fun {_} call => budget call
  scheduled := fun {base} call env events out => LinkedSchedule (imageAt base) env 0 call.cpu events out
  costed := fun {base} call env _ events out cost => LinkedSchedule (imageAt base) env 0 call.cpu events out ∧ cost = events.length
  samePublic := fun {_} a b => SamePublic a b

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨events, out, scheduled, result, platform, bounded, access⟩ := scheduled_geometry call env
    exact ⟨out, events, scheduled, bounded, ⟨result, platform⟩, fun event hit a ha =>
      (List.mem_singleton.mp ha).symm ▸ access event hit⟩
  · intro base a b envA envB same _
    have paired : ∃ events outA outB,
        LinkedSchedule (imageAt base) envA 0 a.cpu events outA ∧ LinkedSchedule (imageAt base) envB 0 b.cpu events outB := by
      by_cases short : (entryCapacity a.cpu).toNat < gcmRequired a.plaintext
      · exact rejected_timing a b same envA envB short
      · exact accepted_timing a b same envA envB (Nat.le_of_not_gt short)
    obtain ⟨events, outA, outB, left, right⟩ := paired
    exact ⟨outA, outB, events, events.length, ⟨left, rfl⟩, ⟨right, rfl⟩⟩
  · intro base call env profile events out cost result
    exact result.1

#print axioms equal
end Crypto.AES128GCMAE.ARM64
