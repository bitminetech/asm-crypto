import Proofs.Poly1305.RISCV64AeadTrace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Poly1305.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access memoryEvent)
open Crypto.HMACSHA256 (BorrowedNative)

def aeadSpecification (mode : AeadMode) : BorrowedNative where
  State := CPU
  Event := List Access
  Call := fun base => AeadInvocation base mode
  Environment := AeadInvocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} call => aeadScope base mode call.cpu call.text call.aad call.capacity
  accesses := List.map memoryEvent
  environmentAccess := fun env => env.event
  permittedEnvironment := fun env => env.permitted
  result := AeadResult
  stepBound := aeadStepBound
  scheduled := fun {base} call env events out => AeadSchedule mode base env.schedule 0 call.cpu events out
  costed := fun {base} call env _ events out cost =>
    AeadSchedule mode base env.schedule 0 call.cpu events out ∧ cost = events.length
  samePublic := SameAeadPublic

theorem aead_equal (mode : AeadMode) : Stateless.Equal (aeadSpecification mode).requirements := by
  refine (aeadSpecification mode).equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, run, result, trace, allowed⟩ := aead_scheduled call env
    exact ⟨out, events, run, trace.cost, result, fun e he access ha => by
      obtain ⟨op, member, rfl⟩ := List.mem_map.mp ha
      exact allowed e he op member⟩
  · intro base a b envA envB same _
    obtain ⟨outA, obsA, actualA, _, traceA, _⟩ := aead_scheduled a envA
    obtain ⟨outB, obsB, actualB, _, traceB, _⟩ := aead_scheduled b envB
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
end Crypto.Poly1305.RISCV64
