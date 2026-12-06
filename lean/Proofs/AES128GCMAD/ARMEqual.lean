import Proofs.AES128GCMAD.ARMOpenScheduled
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.AES128GCMAD.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation observedAccessEvent)
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.AES128CTR.ARM64 (RegisterFrame platformReserved)
open Crypto.AES128GCMAE.ARM64 (Addr)

theorem paired_schedule {base : Addr} (a b : Invocation base) (same : SamePublic a b)
    (envA : a.Environment) (envB : b.Environment) :
    ∃ events outA outB, LinkedSchedule (imageAt base) envA 0 a.cpu events outA ∧
      LinkedSchedule (imageAt base) envB 0 b.cpu events outB := by
  obtain ⟨events, _, _, first, second⟩ := native_pair a b same
  obtain ⟨outA, ranA, _, _⟩ := first.scheduled envA a.permissions 0 a.cpu rfl (fun _ _ => rfl)
  obtain ⟨outB, ranB, _, _⟩ := second.scheduled envB b.permissions 0 b.cpu rfl (fun _ _ => rfl)
  exact ⟨events, outA, outB, ranA, ranB⟩

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {_} call => call.scope
  accesses event := [observedAccessEvent event]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := fun {_} call out => Result call out ∧ RegisterFrame platformReserved call.cpu out
  stepBound := fun {_} call => budget call
  scheduled := fun {base} call env events out => LinkedSchedule (imageAt base) env 0 call.cpu events out
  costed := fun {base} call env profile events out cost =>
    LinkedSchedule (imageAt base) env 0 call.cpu events out ∧ cost = (events.map profile).sum
  samePublic := fun {_} a b => SamePublic a b

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base call env
    obtain ⟨events, out, scheduled, result, platform, bounded, access⟩ := scheduled_geometry call env
    exact ⟨out, events, scheduled, bounded, ⟨result, platform⟩, fun event hit a ha =>
      (List.mem_singleton.mp ha).symm ▸ access event hit⟩
  · intro base a b envA envB same profile
    obtain ⟨events, outA, outB, left, right⟩ := paired_schedule a b same envA envB
    exact ⟨outA, outB, events, (events.map profile).sum, ⟨left, rfl⟩, ⟨right, rfl⟩⟩

#print axioms equal

end Crypto.AES128GCMAD.ARM64

namespace Crypto.AES128GCMAD.ARM64.aes128_gcm_ad

abbrev requirements := Crypto.AES128GCMAD.ARM64.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements := Crypto.AES128GCMAD.ARM64.equal

end Crypto.AES128GCMAD.ARM64.aes128_gcm_ad
