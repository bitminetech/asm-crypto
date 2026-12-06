import Proofs.Ed25519PublicKey.ARM64PublicKeyExecution

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)

open Crypto.X25519.Invert.ARM64 (variableShift skipProduct)

def linkedControl (i : Arm64.Instr) : Bool :=
  match i with
  | .bl _ => true
  | _ => decide (i = scalarShift ∨ i = variableShift ∨ i = skipProduct)

def linkedInstruction (i : Arm64.Instr) : Bool :=
  Crypto.Poly1305.ARM64.localInstruction i || linkedControl i

private theorem localForms {code : List Arm64.Instr} (forms : code.all Crypto.Poly1305.ARM64.localInstruction = true) :
    code.all linkedInstruction = true := by
  apply List.all_eq_true.mpr
  intro i h
  simp [linkedInstruction, List.all_eq_true.mp forms i h]

inductive LinkedReplay : Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | nil (s : Arm64.State) : s.status = .Running → LinkedReplay s [] s
  | step {s out : Arm64.State} {i : Arm64.Instr} {events : List InstructionObservation} {image : Arm64.Program} :
    linkedInstruction i = true → s.status = .Running → image.fetch s.pc = some i →
    image.fetchMem s.mem s.pc = some i →
    LinkedReplay (Arm64.execInstWithSvc Arm64.noSyscalls i s) events out →
    LinkedReplay s (instructionObservation i s :: events) out

def LinkedPath (s out : Arm64.State) : Prop := ∃ events, LinkedReplay s events out

theorem LinkedReplay.from {image s code events out} (native : Replay image s code events out)
    (forms : code.all linkedInstruction = true) : LinkedReplay s events out := by
  induction native with
  | nil s live => exact .nil s live
  | step live listed fetched rest ih =>
    rw [List.all_cons, Bool.and_eq_true] at forms
    exact .step forms.1 live listed fetched (ih forms.2)

theorem LinkedReplay.append {s t out : Arm64.State} {before after : List InstructionObservation}
    (front : LinkedReplay s before t) (back : LinkedReplay t after out) :
    LinkedReplay s (before ++ after) out := by
  induction front with
  | nil => exact back
  | step form live listed fetched _ ih => exact .step form live listed fetched (ih back)

theorem LinkedPath.trans {s t out : Arm64.State} (front : LinkedPath s t) (back : LinkedPath t out) :
    LinkedPath s out := by
  obtain ⟨a, first⟩ := front
  obtain ⟨b, second⟩ := back
  exact ⟨a ++ b, first.append second⟩

theorem LinkedPath.from {image s code events out} (native : Replay image s code events out)
    (forms : code.all linkedInstruction = true) : LinkedPath s out :=
  ⟨events, LinkedReplay.from native forms⟩

private theorem branchForm (delta : Word) : ([Arm64.Instr.bl delta] : List Arm64.Instr).all linkedInstruction = true := by
  simp [linkedInstruction, linkedControl]

private theorem fieldForms (op : Crypto.Ed25519.PublicKey.RISCV64.FieldOperation) :
    (fieldOperations op).all linkedInstruction = true := by cases op <;> decide +kernel

private theorem pointArgForms (op : PointOperation) :
    ∀ i : Fin (pointCallList op).length, (pointArgs (callAt op i)).all linkedInstruction = true := by
  cases op <;> decide +kernel

theorem PointPath.linked {op base s t} (native : PointPath op base s t) : LinkedPath s t := by
  obtain ⟨_, _, p, forms⟩ := native
  exact LinkedPath.from p (localForms forms)

theorem PointCallPath.linked {op i base s} (native : PointCallPath op i base s) :
    LinkedPath s (fieldCallReturned op i s) := by
  obtain ⟨_, a⟩ := native.args
  obtain ⟨_, b⟩ := native.callee
  exact (LinkedPath.from a (pointArgForms op i)).trans ((LinkedPath.from native.branch (branchForm _)).trans
    (LinkedPath.from b (fieldForms (callAt op i).operation)))

attribute [local irreducible] pointFieldPrefix

set_option maxRecDepth 8192 in
theorem PointCoreExecution.linkedPrefix {op base s} (native : PointCoreExecution op base s) :
    ∀ n ≤ (pointCallList op).length, LinkedPath s (pointFieldPrefix op s n) := by
  intro n bound
  induction n with
  | zero =>
    rw [pointFieldPrefix]
    exact native.entry.linked
  | succ n ih =>
    let i : Fin (pointCallList op).length := ⟨n, by omega⟩
    rw [pointFieldPrefix, dif_pos (show n < (pointCallList op).length from i.isLt)]
    exact (ih (by omega)).trans (native.calls i).linked

theorem PointCoreExecution.linked {op base s} (native : PointCoreExecution op base s) :
    LinkedPath s (pointReturned op s) :=
  (native.linkedPrefix _ (by omega)).trans native.ret.linked

theorem MulPath.linked {base s t} (native : MulPath base s t) : LinkedPath s t := by
  obtain ⟨_, _, p, forms⟩ := native
  exact LinkedPath.from p (localForms forms)

theorem MaskExecution.linked {base s} (native : MaskExecution base s) : LinkedPath s (maskReady s) := by
  obtain ⟨_, a⟩ := native.reads
  obtain ⟨_, b⟩ := native.finish
  exact (LinkedPath.from a (by decide +kernel)).trans ((LinkedPath.from native.shift (by decide +kernel)).trans
    (LinkedPath.from b (by decide +kernel)))

set_option maxRecDepth 8192 in
theorem MulRoundExecution.linked {base s} (native : MulRoundExecution base s) : LinkedPath s (mulRound s) :=
  native.prepareDouble.linked.trans ((LinkedPath.from native.linkDouble (branchForm _)).trans
    (native.double.linked.trans (native.prepareAdd.linked.trans ((LinkedPath.from native.linkAdd (branchForm _)).trans
      (native.add.linked.trans (native.mask.linked.trans native.finish.linked))))))

attribute [local irreducible] mulPrefix

set_option maxRecDepth 8192 in
theorem PointMulExecution.linkedPrefix {base s} (native : PointMulExecution base s) :
    ∀ n ≤ 256, LinkedPath s (mulPrefix s n) := by
  intro n bound
  induction n with
  | zero =>
    rw [mulPrefix]
    exact native.entry.linked
  | succ n ih =>
    rw [mulPrefix]
    exact (ih (by omega)).trans (native.round ⟨n, by omega⟩).linked

theorem PointMulExecution.linked {base s} (native : PointMulExecution base s) :
    LinkedPath s (mulReturned s) :=
  (native.linkedPrefix 256 (by decide)).trans native.ret.linked

theorem MulRoundExecution.linkedDoubleEntry {base s} (native : MulRoundExecution base s) :
    LinkedPath s (mulDoubleEntry s) :=
  native.prepareDouble.linked.trans (LinkedPath.from native.linkDouble (branchForm _))

set_option maxRecDepth 8192 in
theorem MulRoundExecution.linkedAddEntry {base s} (native : MulRoundExecution base s) :
    LinkedPath s (mulAddEntry s) :=
  native.prepareDouble.linked.trans ((LinkedPath.from native.linkDouble (branchForm _)).trans
    (native.double.linked.trans (native.prepareAdd.linked.trans (LinkedPath.from native.linkAdd (branchForm _)))))

theorem PowerPath.linked {base s t} (native : PowerPath base s t) : LinkedPath s t := by
  obtain ⟨_, _, p, forms⟩ := native
  exact LinkedPath.from p (localForms forms)

theorem PowerMulPath.linked {base s t} (native : PowerMulPath base s t) : LinkedPath s t := by
  obtain ⟨_, p⟩ := native
  exact LinkedPath.from p (fieldForms .mul)

theorem PowerProbeExecution.linked {base s} (native : PowerProbeExecution base s) :
    LinkedPath s (powerChosen s) := by
  obtain ⟨_, load⟩ := native.load
  exact (LinkedPath.from load (by decide +kernel)).trans ((LinkedPath.from native.shift (by decide +kernel)).trans
    (LinkedPath.from native.branch (by decide +kernel)))

set_option maxRecDepth 8192 in
theorem PowerRoundExecution.linked {base s} (native : PowerRoundExecution base s) : LinkedPath s (powerRound base s) := by
  have before := native.preSquare.linked.trans ((LinkedPath.from native.squareLink (branchForm _)).trans
    (native.square.linked.trans native.probe.linked))
  have join : LinkedPath s (powerRoundSelected base s) := by
    by_cases branch : (powerChosen (squared s)).pc = base + 104#64
    · rw [powerRoundSelected, if_pos branch]
      obtain ⟨next, call, body⟩ := native.product branch
      exact before.trans (next.linked.trans ((LinkedPath.from call (branchForm _)).trans body.linked))
    · rw [powerRoundSelected, if_neg branch]
      exact before
  exact join.trans native.latch.linked

attribute [local irreducible] powerPrefix

set_option maxRecDepth 8192 in
theorem PowerExecution.linkedPrefix {base s} (native : PowerExecution base s) :
    ∀ n ≤ 255, LinkedPath s (powerPrefix base s n) := by
  intro n bound
  induction n with
  | zero =>
    rw [powerPrefix]
    exact native.enter.linked
  | succ n ih =>
    rw [powerPrefix]
    exact (ih (by omega)).trans (native.rounds ⟨n, by omega⟩).linked

theorem PowerExecution.linked {base s} (native : PowerExecution base s) : LinkedPath s (powerReturned base s) :=
  (native.linkedPrefix 255 (by decide)).trans native.ret.linked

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

open Crypto.SHA512Block.ARM64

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
