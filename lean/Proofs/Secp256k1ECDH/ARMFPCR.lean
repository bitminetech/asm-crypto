import Proofs.Secp256k1ECDH.ARMNeutral

namespace Crypto.Secp256k1.ECDH.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305 (Word)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Crypto.Poly1305.ARM64 (routineImage)


private theorem relocate (bytes : List (Array UInt8)) (a b : Word)
    (h : allNeutralFPCR (routineImage bytes a) = true) :
    allNeutralFPCR (routineImage bytes b) = true := h

set_option linter.unusedSimpArgs false

macro "transfer_neutral " t:term : tactic =>
  `(tactic| (have h := $t; simp only [imagesAt, LiftX.ARM64.imageAt, LiftX.ARM64.wrapperImage,
                PointMul.ARM64.imageAt, PointMul.ARM64.mulImage, PointAdd.ARM64.imageAt,
                PointAdd.ARM64.codeImage, PointAdd.ARM64.fieldImage,
                PointDouble.ARM64.imageAt, PointDouble.ARM64.codeImage, PointDouble.ARM64.fieldImage,
                PointAffine.ARM64.imageAt, PointAffine.ARM64.wrapperImage, ModPow.ARM64.imageAt,
                ModPow.ARM64.exponentImage, Crypto.Ed25519.ScalarMul.ARM64.program,
                Crypto.Ed25519.ScalarAdd.ARM64.program, ModSub.ARM64.program] at h ⊢; exact relocate _ _ _ h))

theorem linkedScalar (base : Word) (routine : Image) :
    allNeutralFPCR (imagesAt base routine) = true := by
  cases routine with
  | main =>
    transfer_neutral neutralEntry
  | lift child => cases child with
    | wrapper =>
      transfer_neutral neutralLoader
    | power =>
      transfer_neutral neutralExponent
    | field op => cases op with
      | mul =>
        transfer_neutral neutralFieldMul
      | add =>
        transfer_neutral neutralFieldAdd
      | sub =>
        transfer_neutral neutralFieldSub
  | multiply child => cases child with
    | main =>
      transfer_neutral neutralMultiply
    | add r => cases r with
      | parent =>
        transfer_neutral neutralAddition
      | field op => cases op with
        | mul =>
          transfer_neutral neutralFieldMul
        | add =>
          transfer_neutral neutralFieldAdd
        | sub =>
          transfer_neutral neutralFieldSub
    | double r => cases r with
      | parent =>
        transfer_neutral neutralDoubling
      | field op => cases op with
        | mul =>
          transfer_neutral neutralFieldMul
        | add =>
          transfer_neutral neutralFieldAdd
        | sub =>
          transfer_neutral neutralFieldSub
  | affine child => cases child with
    | wrapper =>
      transfer_neutral neutralAffine
    | leaf op => cases op with
      | exponentiate =>
        transfer_neutral neutralExponent
      | multiply =>
        transfer_neutral neutralFieldMul

inductive FramedSchedule (base : Word) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True))
    (hardware : Arm64.Instr → FramedCPU → FramedCPU → Prop)
    (ambient : Nat → FramedCPU → FramedCPU) :
    Nat → FramedCPU → List InstructionObservation → FramedCPU → Prop where
  | nil (tick) (s) : FramedSchedule base env hardware ambient tick s [] s
  | step {tick} {s next out} {obs} {routine : Image} {op : Arm64.Instr}
      (project : (ambient tick s).cpu = env.advance tick s.cpu)
      (running : (ambient tick s).cpu.status = .Running)
      (site : (imagesAt base routine).fetch (ambient tick s).cpu.pc = some op)
      (fetched : (imagesAt base routine).fetchMem (ambient tick s).cpu.mem (ambient tick s).cpu.pc = some op)
      (effect : hardware op (ambient tick s) next)
      (modeled : next.cpu = execute op (ambient tick s).cpu)
      (tail : FramedSchedule base env hardware ambient (tick + 1) next obs out) :
      FramedSchedule base env hardware ambient tick s
        (instructionObservation op (ambient tick s).cpu :: obs) out

theorem FramedSchedule.preservesFPCR {base : Word} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)}
    {hardware : Arm64.Instr → FramedCPU → FramedCPU → Prop} {ambient : Nat → FramedCPU → FramedCPU}
    {tick s obs out} (path : FramedSchedule base env hardware ambient tick s obs out)
    (frames : ∀ op before after, neutralFPCR op = true → hardware op before after → after.fpcr = before.fpcr) (ambientFrames : ∀ i st, (ambient i st).fpcr = st.fpcr) :
    out.fpcr = s.fpcr := by
  induction path with
  | nil => rfl
  | @step tick s next out obs routine op _ _ site _ effect _ _ ih =>
    exact ih.trans ((frames op _ _ (neutral_of_fetch (linkedScalar base routine) site) effect).trans
      (ambientFrames tick s))

theorem scheduledFPCR {base : Word} {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick s obs out} (path : Crypto.ARM64.Linked.LinkedSchedule (imagesAt base) env tick s obs out) (fpcr : BitVec 32) :
    FramedSchedule base env framedStep (framedAmbient env) tick ⟨s, fpcr⟩ obs ⟨out, fpcr⟩ := by
  induction path with
  | nil => exact .nil _ _
  | step _ running site fetched _ _ _ ih => exact .step rfl running site fetched rfl rfl ih

#print axioms FramedSchedule.preservesFPCR
#print axioms scheduledFPCR

end Crypto.Secp256k1.ECDH.ARM64
