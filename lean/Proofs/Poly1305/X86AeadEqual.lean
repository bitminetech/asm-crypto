import Proofs.Poly1305.X86AeadTrace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.HMACSHA256 (BorrowedNative)

def aeadSpecification (mode : AeadMode) : BorrowedNative where
  State := Cpu
  Event := Event
  Call := fun base => AeadInvocation base mode
  Environment := AeadInvocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} call => aeadScope base mode call.cpu call.text call.aad call.capacity
  accesses := fun e => [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess := fun env => env.event
  permittedEnvironment := fun env => env.permitted
  result := AeadResult
  stepBound := aeadStepBound
  scheduled := fun {base} call env events out => AeadSchedule mode base call.authority env 0 call.cpu events out
  costed := fun {base} call env _ events out cost =>
    AeadSchedule mode base call.authority env 0 call.cpu events out ∧ cost = events.length
  samePublic := SameAeadPublic

theorem aead_equal (mode : AeadMode) : Stateless.Equal (aeadSpecification mode).requirements := by
  refine (aeadSpecification mode).equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, run, result, trace, allowed⟩ := aead_scheduled call env
    exact ⟨out, events, run, trace.cost, result, fun e he access ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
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
end Crypto.Poly1305.X86_64
