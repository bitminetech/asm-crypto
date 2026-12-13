import Proofs.Poly1305.ARM64AeadEqual
import Proofs.ChaCha20.ARM64BlockEqual

namespace Crypto.Poly1305.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.ChaCha20.ARM64 (FramedState FramedBlockSchedule blockFramedStep blockFramedAmbient execute)

structure EncryptInvocation (base : Word) where
  call : AeadInvocation base .seal
  fpcr : BitVec 32

/-- FPCR carried by instructions from the AEAD routine and its Poly1305 callees. -/
inductive FramedLinkedSchedule (base : Word) {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → FramedState → List InstructionObservation → FramedState → Prop where
  | nil (tick state) : FramedLinkedSchedule base env tick state [] state
  | step {tick : Nat} {before next out : FramedState} {op : Arm64.Instr}
      {routine : LinkedRoutine} {rest : List InstructionObservation}
      (admitted : LinkedOperation op)
      (live : (blockFramedAmbient env tick before).cpu.status = .Running)
      (site : (routine.program base).fetch (blockFramedAmbient env tick before).cpu.pc = some op)
      (fetch : (routine.program base).fetchMem (blockFramedAmbient env tick before).cpu.mem
        (blockFramedAmbient env tick before).cpu.pc = some op)
      (effect : blockFramedStep op (blockFramedAmbient env tick before) next)
      (tail : FramedLinkedSchedule base env (tick + 1) next rest out) :
      FramedLinkedSchedule base env tick before
        (instructionObservation op (blockFramedAmbient env tick before).cpu :: rest) out

theorem FramedLinkedSchedule.preservesFPCR {base : Word} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {tick before obs out}
    (run : FramedLinkedSchedule base env tick before obs out) : out.fpcr = before.fpcr := by
  induction run with
  | nil => rfl
  | step _ _ _ _ effect _ later =>
    unfold blockFramedStep at effect
    rw [later, effect]
    rfl

inductive FramedAeadSchedule (base : Word) {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → FramedState → List InstructionObservation → FramedState → Prop where
  | poly {tick s t events} (run : FramedLinkedSchedule base env tick s events t) :
      FramedAeadSchedule base env tick s events t
  | cipher {tick s t events}
      (run : FramedBlockSchedule (LinkedRoutine.chaCha20.address base) env blockFramedStep (blockFramedAmbient env)
        tick s events t) : FramedAeadSchedule base env tick s events t
  | append {tick s t u first last} (front : FramedAeadSchedule base env tick s first t)
      (back : FramedAeadSchedule base env (tick + first.length) t last u) :
      FramedAeadSchedule base env tick s (first ++ last) u

theorem FramedAeadSchedule.preservesFPCR {base : Word} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {tick before obs out}
    (run : FramedAeadSchedule base env tick before obs out) : out.fpcr = before.fpcr := by
  induction run with
  | poly run => exact run.preservesFPCR
  | cipher run =>
    refine run.preservesFPCR ?_ (fun _ _ => rfl)
    intro op s t admitted effect
    unfold blockFramedStep at effect
    rw [effect]
  | append _ _ first last => exact last.trans first

private theorem AeadSchedule.framed {base : Word} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {tick before obs out}
    (run : AeadSchedule base env tick before obs out) (fpcr : BitVec 32) :
    FramedAeadSchedule base env tick ⟨before, fpcr⟩ obs ⟨out, fpcr⟩ := by
  induction run with
  | poly run =>
    apply FramedAeadSchedule.poly
    induction run with
    | nil => exact .nil _ _
    | step admitted live site fetch _ _ _ later => exact .step admitted live site fetch rfl later
  | cipher run =>
    apply FramedAeadSchedule.cipher
    induction run with
    | nil => exact .nil _ _
    | step allowed running fetched _ _ _ later => exact .step rfl running allowed fetched rfl rfl later
  | append _ _ a b => exact .append a b

def encryptSpecification : BorrowedNative where
  State := FramedState
  Event := InstructionObservation
  Call := EncryptInvocation
  Environment := fun c => c.call.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => aeadScope base .seal c.call.cpu c.call.text c.call.aad c.call.capacity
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

namespace encrypt

def requirements : Stateless.Requirements := encryptSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine encryptSpecification.equal ?_ ?_ (fun _ => ()) ?_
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

end encrypt
end Crypto.Poly1305.ARM64

namespace Crypto.AeadEncrypt.ARM64.chacha20_aead_encrypt

def requirements : Crypto.Baseline.Stateless.Requirements := Crypto.Poly1305.ARM64.encrypt.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements := Crypto.Poly1305.ARM64.encrypt.equal

end Crypto.AeadEncrypt.ARM64.chacha20_aead_encrypt
