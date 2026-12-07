import Proofs.Ed25519PublicKey.ARM64LinkedEncoderPath
import Proofs.Ed25519PublicKey.ARM64LinkedPowerPath
import Proofs.Ed25519PublicKey.ARM64LinkedPointPath
import Proofs.Ed25519PublicKey.ARM64PublicKeyExecution
import Proofs.Ed25519PublicKey.ARM64LinkedCore

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)

private theorem localForms {code : List Arm64.Instr} (forms : code.all Crypto.Poly1305.ARM64.localInstruction = true) :
    code.all linkedInstruction = true := by
  apply List.all_eq_true.mpr
  intro i h
  simp [linkedInstruction, List.all_eq_true.mp forms i h]

private theorem branchForm (delta : Word) : ([Arm64.Instr.bl delta] : List Arm64.Instr).all linkedInstruction = true := by
  simp [linkedInstruction, linkedControl]

theorem blockLinked {base s t} (native : BlockPath base s t) : LinkedPath s t := by
  obtain ⟨_, _, path, forms⟩ := native
  exact LinkedPath.from path (localForms forms)

private theorem finalLinked {base s t} (native : FinalPath base s t) : LinkedPath s t := by
  obtain ⟨_, _, path, forms⟩ := native
  exact LinkedPath.from path (localForms forms)

theorem updateLinked {base s t} (native : UpdatePath base s t) : LinkedPath s t := by
  obtain ⟨_, _, path, forms⟩ := native
  exact LinkedPath.from path (localForms forms)

private theorem wrapperLinked {base s t} (native : WrapperPath base s t) : LinkedPath s t := by
  obtain ⟨_, _, path, forms⟩ := native
  exact LinkedPath.from path (localForms forms)

theorem seedFinalLinked {base s} (native : SeedFinalPath base s) : LinkedPath s (seedFinalReturned s) :=
  (finalLinked native.before).trans ((LinkedPath.from native.call (branchForm _)).trans
    ((blockLinked native.compression).trans (finalLinked native.after)))

attribute [local irreducible] wrapperFinalized wrapperReturned wrapperUpdated wrapperInitialized

set_option maxRecDepth 8192 in
theorem seedWrapper_linked {base s} (native : SeedWrapperPath base s) : LinkedPath s (wrapperReturned s) := by
  obtain ⟨_, init⟩ := native.init
  have start := (wrapperLinked native.start).trans ((LinkedPath.from native.callInit (branchForm _)).trans (LinkedPath.from init (by decide +kernel)))
  have update := (wrapperLinked native.prepareUpdate).trans ((LinkedPath.from native.callUpdate (branchForm _)).trans (updateLinked native.update))
  have finalize : LinkedPath (wrapperFinalEntry s) (wrapperFinalized s) := by
    unfold wrapperFinalized
    exact seedFinalLinked native.finalize
  have finish := (wrapperLinked native.prepareFinal).trans ((LinkedPath.from native.callFinal (branchForm _)).trans
    (finalize.trans (wrapperLinked native.finish)))
  exact start.trans (update.trans finish)

theorem ExpandPath.linked {windows base s t} (native : ExpandPath windows base s t) : LinkedPath s t := by
  obtain ⟨_, _, replay, forms⟩ := native
  exact LinkedPath.from replay (localForms forms)

attribute [local irreducible] expandReturned expandSHAEntry

set_option maxRecDepth 8192 in
theorem expand_linkedSave {windows : Bool} {base : Word} {s : Arm64.State}
    (place : ExpandPlacement windows base s) (entry : s.pc = base)
    (code : (expandProgram windows base).CodeLoaded s.mem) : LinkedPath s (expandSaved s) :=
  (ExpandPath.fragment (expand_decodes windows).1 (by simpa using entry) code place.savedLive).linked

theorem expand_linkedHeader {windows : Bool} {base : Word} {s : Arm64.State}
    (place : ExpandPlacement windows base s) (entry : s.pc = base)
    (code : (expandProgram windows base).CodeLoaded s.mem) : LinkedPath s (expandHeader s) := by
  have save : ExpandPath windows base s (expandSaved s) :=
    ExpandPath.fragment (expand_decodes windows).1 (by simpa using entry) code place.savedLive
  have header := ExpandPath.fragment (expand_decodes windows).2.1 place.savedPC (save.keepCode code) place.headerLive
  exact save.linked.trans header.linked

theorem ExpandExecution.linkedSHAEntry {windows base s} (native : ExpandExecution windows base s) :
    LinkedPath s (expandSHAEntry windows s) :=
  native.setup.linked.trans (LinkedPath.from native.link (by cases windows <;> decide +kernel))

theorem ExpandExecution.linkedDigest {windows base s} (native : ExpandExecution windows base s) :
    LinkedPath s (expandDigest windows s) :=
  native.linkedSHAEntry.trans (seedWrapper_linked native.hash)

theorem seedWrapper_linkedInitEntry {base s} (native : SeedWrapperPath base s) :
    LinkedPath s (wrapperInitEntry s) :=
  (wrapperLinked native.start).trans (LinkedPath.from native.callInit (by decide +kernel))

theorem ExpandExecution.linked {windows base s} (native : ExpandExecution windows base s) :
    LinkedPath s (expandReturned windows s) :=
  native.linkedDigest.trans native.clampReturn.linked

theorem PublicKeyPath.linked {base s t} (native : PublicKeyPath base s t) : LinkedPath s t := by
  obtain ⟨_, _, checked, forms⟩ := native
  exact LinkedPath.from checked (localForms forms)

attribute [local irreducible] publicKeyExpanded publicKeyMultiplied publicKeyEncoded publicKeyReturned

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem PublicKeyExecution.linked {windows base s} (native : PublicKeyExecution windows base s) :
    LinkedPath s (publicKeyReturned windows base s) := by
  have expanded : LinkedPath s (publicKeyExpanded windows s) := by
    unfold publicKeyExpanded
    exact native.prepareExpand.linked.trans ((LinkedPath.from native.callExpand (branchForm _)).trans native.expand.linked)
  have multiplied : LinkedPath (publicKeyExpanded windows s) (publicKeyMultiplied windows s) := by
    unfold publicKeyMultiplied
    exact native.prepareMul.linked.trans ((LinkedPath.from native.callMul (branchForm _)).trans native.multiply.linked)
  have encoded : LinkedPath (publicKeyMultiplied windows s) (publicKeyEncoded windows base s) := by
    unfold publicKeyEncoded
    exact native.prepareEncode.linked.trans ((LinkedPath.from native.callEncode (branchForm _)).trans native.encode.linked)
  exact expanded.trans (multiplied.trans (encoded.trans native.complete.linked))

theorem PublicKeyExecution.linkedExpandEntry {windows base s} (native : PublicKeyExecution windows base s) :
    LinkedPath s (publicKeyExpandEntry s) :=
  native.prepareExpand.linked.trans (LinkedPath.from native.callExpand (branchForm _))

set_option maxRecDepth 8192 in
theorem PublicKeyExecution.linkedMulEntry {windows base s} (native : PublicKeyExecution windows base s) :
    LinkedPath s (publicKeyMultiplyEntry windows s) := by
  have expanded : LinkedPath s (publicKeyExpanded windows s) := by
    unfold publicKeyExpanded
    exact native.prepareExpand.linked.trans ((LinkedPath.from native.callExpand (branchForm _)).trans native.expand.linked)
  exact expanded.trans (native.prepareMul.linked.trans (LinkedPath.from native.callMul (branchForm _)))

set_option maxRecDepth 8192 in
theorem PublicKeyExecution.linkedEncodeEntry {windows base s} (native : PublicKeyExecution windows base s) :
    LinkedPath s (publicKeyEncodeEntry windows s) := by
  have multiplied : LinkedPath (publicKeyMultiplyEntry windows s) (publicKeyMultiplied windows s) := by
    unfold publicKeyMultiplied
    exact native.multiply.linked
  exact native.linkedMulEntry.trans (multiplied.trans (native.prepareEncode.linked.trans
    (LinkedPath.from native.callEncode (branchForm _))))

end Crypto.Ed25519.PublicKey.ARM64
