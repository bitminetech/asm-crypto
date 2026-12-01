import Proofs.Poly1305.ARM64AeadScheduled
import Proofs.Poly1305.ARM64AeadTrace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)

def aeadSpecification (mode : AeadMode) : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := fun base => AeadInvocation base mode
  Environment := AeadInvocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} call => aeadScope base mode call.cpu call.text call.aad call.capacity
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := AeadResult
  stepBound := aeadStepBound
  scheduled := fun {base} call env events out => AeadSchedule base env 0 call.cpu events out
  costed := fun {base} call env _ events out cost => AeadSchedule base env 0 call.cpu events out ∧ cost = events.length
  samePublic := SameAeadPublic

theorem aead_equal (mode : AeadMode) : Stateless.Equal (aeadSpecification mode).requirements := by
  refine (aeadSpecification mode).equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, native, bound, result, _, allowed⟩ := aead_scheduled call env
    exact ⟨out, events, native, bound, result, fun e he access ha =>
      (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, obsA, actualA, _, _, traceA, _⟩ := aead_scheduled a envA
    obtain ⟨outB, obsB, actualB, _, _, traceB, _⟩ := aead_scheduled b envB
    rw [← traceA.public same traceB] at actualB
    exact ⟨outA, outB, obsA, obsA.length, ⟨actualA, rfl⟩, ⟨actualB, rfl⟩⟩
  · intro base call env _ events out cost h
    exact h.1

namespace chacha20_aead_encrypt

def requirements : Stateless.Requirements := (aeadSpecification .seal).requirements

theorem equal : Stateless.Equal requirements := aead_equal .seal

end chacha20_aead_encrypt

namespace chacha20_aead_decrypt

def requirements : Stateless.Requirements := (aeadSpecification .openPacket).requirements

theorem equal : Stateless.Equal requirements := aead_equal .openPacket

end chacha20_aead_decrypt
end Crypto.Poly1305.ARM64
