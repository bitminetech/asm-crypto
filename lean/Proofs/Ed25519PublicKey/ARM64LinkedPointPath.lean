import Proofs.Ed25519PublicKey.ARM64LinkedCore
import Proofs.Ed25519PublicKey.ARM64PointMulExecution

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

end Crypto.Ed25519.PublicKey.ARM64
