import Proofs.Ed25519PublicKey.ARM64LinkedPowerPath
import Proofs.Ed25519PublicKey.ARM64EncodeReplay

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)

private theorem fieldForms (op : Crypto.Ed25519.PublicKey.RISCV64.FieldOperation) :
    (fieldOperations op).all linkedInstruction = true := by cases op <;> decide +kernel

private theorem localForms {code : List Arm64.Instr} (forms : code.all Crypto.Poly1305.ARM64.localInstruction = true) :
    code.all linkedInstruction = true := by
  apply List.all_eq_true.mpr
  intro i h
  simp [linkedInstruction, List.all_eq_true.mp forms i h]

private theorem branchForm (delta : Word) : ([Arm64.Instr.bl delta] : List Arm64.Instr).all linkedInstruction = true := by
  simp [linkedInstruction, linkedControl]

theorem EncodePath.linked {base s t} (native : EncodePath base s t) : LinkedPath s t := by
  obtain ⟨_, _, replay, forms⟩ := native
  exact LinkedPath.from replay (localForms forms)

theorem EncodeCallExecution.linked {off target args base s}
    (native : EncodeCallExecution off target args base s) : LinkedPath s (encodeCallEntry off target args s) :=
  native.prepare.linked.trans (LinkedPath.from native.entry (branchForm _))

attribute [local irreducible] encSaved encPowered encX encY encCanonX encCanonY encodeReturned

theorem PointEncodeExecution.linkedPowerEntry {base s} (native : PointEncodeExecution base s) :
    LinkedPath s (encPowerEntry s) :=
  native.save.linked.trans native.powLink.linked

set_option maxRecDepth 8192 in
theorem PointEncodeExecution.linkedBeforeFinish {base s} (native : PointEncodeExecution base s) :
    LinkedPath s (encCanonY base s) := by
  obtain ⟨_, x⟩ := native.xMul
  obtain ⟨_, y⟩ := native.yMul
  obtain ⟨_, fx⟩ := native.xFrozen
  obtain ⟨_, fy⟩ := native.yFrozen
  have start : LinkedPath s (encPowered base s) := by
    unfold encPowered
    exact native.save.linked.trans (native.powLink.linked.trans native.power.linked)
  have products := native.xLink.linked.trans ((LinkedPath.from x (fieldForms .mul)).trans
    (native.yLink.linked.trans (LinkedPath.from y (fieldForms .mul))))
  have freezes := native.freezeX.linked.trans ((LinkedPath.from fx (by decide +kernel)).trans
    (native.freezeY.linked.trans (LinkedPath.from fy (by decide +kernel))))
  exact start.trans (products.trans freezes)

theorem PointEncodeExecution.linked {base s} (native : PointEncodeExecution base s) :
    LinkedPath s (encodeReturned base s) :=
  native.linkedBeforeFinish.trans native.complete.linked

set_option maxRecDepth 8192 in
theorem PointEncodeExecution.linkedStored {base s} (native : PointEncodeExecution base s)
    (place : PointEncodePlacement base s) : LinkedPath s (encodeStored base s) := by
  have out := encodeFinish_effect (encCanonY base s) place.finish
  have written := EncodePath.fragment encode_decodes.2.2.2.2.2.2.2.2.2.2.2.1 place.finishPC place.finishText
    (out.status.trans place.finishLive)
  exact native.linkedBeforeFinish.trans written.linked

end Crypto.Ed25519.PublicKey.ARM64
