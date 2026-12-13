import Proofs.Poly1305.ARM64EncryptStandard

namespace Crypto.Poly1305.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.ChaCha20.ARM64 (FramedState FramedBlockSchedule blockFramedStep blockFramedAmbient execute)

structure DecryptInvocation (base : Word) where
  call : AeadInvocation base .openPacket
  fpcr : BitVec 32

def decryptSpecification : BorrowedNative where
  State := FramedState
  Event := InstructionObservation
  Call := DecryptInvocation
  Environment := fun c => c.call.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => aeadScope base .openPacket c.call.cpu c.call.text c.call.aad c.call.capacity
  accesses e := [observedAccessEvent e]
  environmentAccess env tick state := env.event tick state.cpu
  permittedEnvironment env tick state := env.accesses tick state.cpu trivial
  result c out := AeadResult c.call out.cpu ∧ out.fpcr = c.fpcr
  stepBound c := aeadStepBound c.call
  scheduled := fun {base} c env events out =>
    AeadSchedule base env 0 c.call.cpu events out.cpu ∧ FramedAeadSchedule base env 0 ⟨c.call.cpu, c.fpcr⟩ events out
  costed := fun {base} c env _ events out cost =>
    AeadSchedule base env 0 c.call.cpu events out.cpu ∧ FramedAeadSchedule base env 0 ⟨c.call.cpu, c.fpcr⟩ events out ∧
      cost = events.length
  samePublic a b := SameAeadPublic a.call b.call

namespace decrypt

def requirements : Stateless.Requirements := decryptSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine decryptSpecification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨out, obs, actual, bound, result, _, owned⟩ := aead_scheduled c.call env
    exact ⟨⟨out, c.fpcr⟩, obs, ⟨actual, actual.framed c.fpcr⟩, bound, ⟨result, rfl⟩,
      fun e h a ha => (List.mem_singleton.mp ha).symm ▸ owned e h⟩
  · intro base a b envA envB same _
    obtain ⟨outA, obsA, runA, _, _, traceA, _⟩ := aead_scheduled a.call envA
    obtain ⟨outB, obsB, runB, _, _, traceB, _⟩ := aead_scheduled b.call envB
    rw [← traceA.public same traceB] at runB
    exact ⟨⟨outA, a.fpcr⟩, ⟨outB, b.fpcr⟩, obsA, obsA.length,
      ⟨runA, runA.framed a.fpcr, rfl⟩, ⟨runB, runB.framed b.fpcr, rfl⟩⟩
  · intro base c env _ events out cost h
    exact ⟨h.1, h.2.1⟩

end decrypt
end Crypto.Poly1305.ARM64

namespace Crypto.AeadDecrypt.ARM64.chacha20_aead_decrypt

def requirements : Crypto.Baseline.Stateless.Requirements := Crypto.Poly1305.ARM64.decrypt.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements := Crypto.Poly1305.ARM64.decrypt.equal

end Crypto.AeadDecrypt.ARM64.chacha20_aead_decrypt
