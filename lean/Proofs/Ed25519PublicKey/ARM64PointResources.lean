import Proofs.Ed25519PublicKey.ARM64SnapshotGrants
import Proofs.Ed25519PublicKey.ARM64AddressGeometry
import Proofs.Ed25519PublicKey.ARM64LinkedGrantsCore
import Proofs.Ed25519PublicKey.ARM64PointReturnGrant

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)
open Crypto.Reference.SHA512Block (Word)

def PointStackGrants (sp : Word) (s : Arm64.State) : Prop :=
  ∀ off : Nat, off + 8 ≤ 1504 →
    let addr := sp - 1504#64 + BitVec.ofNat 64 off
    s.mem.canRead addr 8 = true ∧ s.mem.canWrite addr 8 = true

theorem PointStackGrants.transport {sp : Word} {s t : Arm64.State} (grant : PointStackGrants sp s)
    (path : LinkedPath s t) : PointStackGrants sp t := by
  obtain ⟨events, trace⟩ := path
  intro off fits
  exact ⟨trace.keepsReadable _ 8 (grant off fits).1, trace.keepsWritable _ 8 (grant off fits).2⟩

private def pointLocalsOffset : PointOperation → Nat
  | .doubling => 256
  | .addition => 64

private theorem pointRound_stackOffset (sp : Word) :
    sp - 768#64 = sp - 1504#64 + 736#64 := by
  rw [show 1504#64 = 768#64 + 736#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]

private theorem pointLocals_stackOffset (sp : Word) (op : PointOperation) :
    sp - 768#64 - 96#64 - (coreLocals op).zeroExtend 64 =
      sp - 1504#64 + BitVec.ofNat 64 (pointLocalsOffset op) := by
  rw [BitVec.sub_sub, BitVec.sub_sub]
  have sum : 1504#64 = 768#64 + (96#64 + (coreLocals op).zeroExtend 64) +
      BitVec.ofNat 64 (pointLocalsOffset op) := by cases op <;> rfl
  rw [sum, ← BitVec.sub_sub sp (768#64 + (96#64 + (coreLocals op).zeroExtend 64)), BitVec.sub_add_cancel]

theorem snapshotFrame_fromStack {root : Word} {s : Arm64.State} (depth : Nat)
    (available : 1504 ≤ root.toNat) (aligned : root &&& 15#64 = 0#64)
    (extent : depth + 96 ≤ 1504) (multiple : depth % 16 = 0)
    (stack : s.sp = root - BitVec.ofNat 64 depth) (grant : PointStackGrants root s) :
    SnapshotFrameGrant s ∧
    ∀ i : Fin 12, s.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  let off := 1504 - (depth + 96)
  have frameEq : s.sp - 96#64 = root - BitVec.ofNat 64 (depth + 96) := by
    rw [stack, BitVec.sub_sub, BitVec.ofNat_add]
  have save : s.sp - 96#64 = root - 1504#64 + BitVec.ofNat 64 off := by
    have total : (1504#64 : Word) = BitVec.ofNat 64 (depth + 96) + BitVec.ofNat 64 off := by
      have n : depth + 96 + off = 1504 := by unfold off; omega
      rw [← BitVec.ofNat_add, n]
    rw [frameEq, total, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have slots (i : Fin 12) :
      s.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true ∧
      s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [save]
    have g := grant (off + 8 * i.val) (by unfold off; have := i.isLt; omega)
    dsimp only at g
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at g
    exact g
  refine ⟨⟨?_, ?_, fun i => (slots i).2⟩, fun i => (slots i).1⟩
  · unfold Arm64.State.spAligned
    rw [stack]
    exact beq_iff_eq.mpr (subAligned root depth (by omega) multiple aligned)
  · have frameMultiple : (depth + 96) % 16 = 0 := by rw [Nat.add_mod, multiple]
    rw [frameEq]
    exact subAligned root (depth + 96) (by omega) frameMultiple aligned

private theorem prepareSnapshots_keepsGrants {root : Word} {s : Arm64.State} (op : PointOperation)
    (grant : PointStackGrants root s) : PointStackGrants root (pointTarget op s) := by
  intro off fits
  have first : (pointSaveCode op).all linkedInstruction = true := by cases op <;> decide +kernel
  have second : captureSetup.all linkedInstruction = true := by decide +kernel
  exact ⟨decoded_keepsReadable _ _ _ _ second (decoded_keepsReadable _ _ _ _ first (grant off fits).1),
    decoded_keepsWritable _ _ _ _ second (decoded_keepsWritable _ _ _ _ first (grant off fits).2)⟩

private theorem snapshot_fromStack {root : Word} {s : Arm64.State} (src : Arm64.Reg)
    (operand : src = .x1 ∨ src = .x2) (dstOff sourceAt targetAt : Nat)
    (small : dstOff + 128 ≤ 4096) (sourceFits : sourceAt + 128 ≤ 1504)
    (targetFits : targetAt + dstOff + 128 ≤ 1504)
    (source : s.readReg64 src = root - 1504#64 + BitVec.ofNat 64 sourceAt)
    (target : s.readReg64 .x15 = root - 1504#64 + BitVec.ofNat 64 targetAt)
    (grant : PointStackGrants root s) :
    SnapshotSequenceGrant s src dstOff := by
  apply snapshotSequence_grants _ _ _ operand
  · intro i k
    rw [snapshotSrc, source, show 32 * i.val = 0 + 32 * i.val by omega, copyOffset 0 i (by decide), Nat.zero_add]
    have g := (grant (sourceAt + 32 * i.val + 8 * k.val)
      (by have := i.isLt; have := k.isLt; omega)).1
    rw [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at g
    exact g
  · intro i k
    rw [snapshotDst, target, copyOffset dstOff i small]
    have g := (grant (targetAt + (dstOff + 32 * i.val) + 8 * k.val)
      (by have := i.isLt; have := k.isLt; omega)).2
    rw [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at g
    exact g

attribute [local irreducible] pointOperands pointWorked pointReturned

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem pointSnapshots_fromStack {op s root}
    (available : 1504 ≤ root.toNat) (aligned : root &&& 15#64 = 0#64)
    (stack : s.sp = root - 768#64)
    (leftSource : s.readReg64 .x1 = s.sp)
    (rightSource : op = .addition → s.readReg64 .x2 = s.sp + 256#64)
    (grant : PointStackGrants root s) :
    SnapshotFrameGrant s ∧ SnapshotSequenceGrant (pointTarget op s) .x1 0 ∧
      (op = .addition → SnapshotSequenceGrant (pointLeft op s) .x2 128) := by
  obtain ⟨frame, _⟩ := snapshotFrame_fromStack 768 available aligned (by decide) (by decide) stack grant
  have source : (pointTarget op s).readReg64 .x1 = root - 1504#64 + BitVec.ofNat 64 736 := by
    rw [pointTarget_argument op s frame .x1 (.inl rfl), leftSource, stack]
    exact pointRound_stackOffset root
  have x15 : (pointTarget op s).readReg64 .x15 =
      root - 1504#64 + BitVec.ofNat 64 (pointLocalsOffset op) := by
    rw [pointTarget_stack op s frame, stack]
    exact pointLocals_stackOffset root op
  have targetGrant := prepareSnapshots_keepsGrants op grant
  have left := snapshot_fromStack .x1 (.inl rfl) 0 736 (pointLocalsOffset op) (by decide) (by decide)
    (by cases op <;> decide) source x15 targetGrant
  have right (addition : op = .addition) : SnapshotSequenceGrant (pointLeft op s) .x2 128 := by
    let first := pointTarget op s
    let next := pointLeft op s
    have shape : snapshotPrefix first .x1 0 4 = next := snapshotPrefix_code _ _ _ _
    have nextGrant : PointStackGrants root next := by
      rw [← shape]
      intro off fits
      exact ⟨snapshotKeepsReadable first .x1 0 4 _ _ (targetGrant off fits).1,
        snapshotKeepsWritable first .x1 0 4 _ _ (targetGrant off fits).2⟩
    have copied (n : Nat) (fits : n ≤ 4) : (snapshotPrefix first .x1 0 n).readReg64 .x2 = first.readReg64 .x2 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        let i : Fin 4 := ⟨n, by omega⟩
        have view := snapshotCoordinate_effect (snapshotPrefix first .x1 0 n) .x1 (32*n) (0 + 32*n)
          (.inl rfl) (left.each i)
        rw [snapshotPrefix]
        exact view.right.trans (ih (by omega))
    have rhs : next.readReg64 .x2 = root - 1504#64 + BitVec.ofNat 64 992 := by
      rw [← shape, copied 4 (by decide), show first.readReg64 .x2 = _ from pointTarget_argument op s frame .x2 (.inr rfl),
        rightSource addition, stack, pointRound_stackOffset, BitVec.add_assoc]
      rfl
    have x15' : next.readReg64 .x15 = root - 1504#64 + BitVec.ofNat 64 (pointLocalsOffset op) := by
      rw [← shape]
      exact (snapshotPrefix_geometry first .x1 0 (.inl rfl) left 4 (by decide)).2.1.trans x15
    exact snapshot_fromStack .x2 (.inr rfl) 128 992 (pointLocalsOffset op) (by decide) (by decide)
      (by cases op <;> decide) rhs x15' nextGrant
  exact ⟨frame, left, right⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem pointResources_fromStack {op base s root} (place : PointCorePlacement op base s)
    (native : PointCoreExecution op base s)
    (available : 1504 ≤ root.toNat) (aligned : root &&& 15#64 = 0#64)
    (stack : s.sp = root - 768#64)
    (leftSource : s.readReg64 .x1 = s.sp)
    (rightSource : op = .addition → s.readReg64 .x2 = s.sp + 256#64)
    (grant : PointStackGrants root s) :
    SnapshotFrameGrant s ∧ SnapshotSequenceGrant (pointTarget op s) .x1 0 ∧
      (op = .addition → SnapshotSequenceGrant (pointLeft op s) .x2 128) ∧ PointReturnRead op s := by
  obtain ⟨frame, left, right⟩ := pointSnapshots_fromStack available aligned stack leftSource rightSource grant
  have reads := (snapshotFrame_fromStack 768 available aligned (by decide) (by decide) stack grant).2
  exact ⟨frame, left, right, pointReturnRead_fromEntry place native frame left right reads⟩

end Crypto.Ed25519.PublicKey.ARM64
