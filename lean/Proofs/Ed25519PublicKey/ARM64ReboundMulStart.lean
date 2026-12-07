import Proofs.Ed25519PublicKey.ARM64ReboundRootPoint
import Proofs.Ed25519PublicKey.ARM64MulNeutralTrace
import Proofs.Ed25519PublicKey.ARM64SnapshotSequence
import Proofs.Ed25519PublicKey.ARM64MulEntryGeometry

namespace Crypto.Ed25519.PublicKey.ARM64.Rebound

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (enter_caller)
open Crypto.Reference.SHA512Block (Word)

structure PointStartGrants (s : Arm64.State) : Prop where
  frame : Crypto.Ed25519.PublicKey.ARM64.SnapshotFrameGrant s
  table : SnapshotSequenceGrant (mulPointers s) .x2 256
  neutral : MulNeutralGrant s

private theorem mulSaveCursor (s : Arm64.State) (frame : Crypto.Ed25519.PublicKey.ARM64.SnapshotFrameGrant s) :
    (mulSaved s).pc = s.pc + 32#64 ∧ (mulSaved s).status = s.status := by
  unfold mulSaved mulSave
  rw [enter_caller s 384#12 frame.aligned frame.frameAligned frame.write]
  refine ⟨?_, rfl⟩
  change s.pc + 28#64 + 4#64 = s.pc + 32#64
  rw [BitVec.add_assoc]
  rfl

private theorem mulPointerCursor (s : Arm64.State) :
    (runDecoded mulPointerCode s).pc = s.pc + 12#64 ∧
      (runDecoded mulPointerCode s).status = s.status := by
  refine ⟨?_, rfl⟩
  change s.pc + 4#64 + 4#64 + 4#64 = s.pc + 12#64
  rw [BitVec.add_assoc s.pc, BitVec.add_assoc s.pc]
  rfl

private theorem snapshotPrefix_pc (s : Arm64.State) (src : Arm64.Reg) (offset : Nat)
    (operand : src = .x1 ∨ src = .x2) (grant : SnapshotSequenceGrant s src offset) :
    ∀ n ≤ 4, (snapshotPrefix s src offset n).pc = s.pc + BitVec.ofNat 64 (24 * n) := by
  intro n bound
  induction n with
  | zero => simp [snapshotPrefix]
  | succ n ih =>
    let i : Fin 4 := ⟨n, by omega⟩
    have effect := snapshotCoordinate_effect (snapshotPrefix s src offset n) src (32 * n) (offset + 32 * n)
      operand (grant.each i)
    rw [snapshotPrefix, show (runDecoded (snapshotCoordinate src (32 * n) (offset + 32 * n))
      (snapshotPrefix s src offset n)).pc = _ from effect.pc, ih (by omega), BitVec.add_assoc,
      ← show BitVec.ofNat 64 24 = 24#64 from rfl, ← BitVec.ofNat_add]
    congr 2

private theorem baseSnapshotStatus (s : Arm64.State) (grant : SnapshotSequenceGrant s .x2 256) :
    ∀ n ≤ 4, (snapshotPrefix s .x2 256 n).status = s.status := by
  intro n bound
  induction n with
  | zero => rfl
  | succ n ih =>
    let i : Fin 4 := ⟨n, by omega⟩
    exact (snapshotCoordinate_effect _ .x2 (32 * n) (256 + 32 * n) (.inr rfl) (grant.each i)).status.trans (ih (by omega))

private theorem baseSavedCursor (s : Arm64.State) (grant : SnapshotSequenceGrant (mulPointers s) .x2 256) :
    (mulBaseSaved s).pc = (mulPointers s).pc + 96#64 ∧
      (mulBaseSaved s).status = (mulPointers s).status := by
  have code : snapshotPrefix (mulPointers s) .x2 256 4 = mulBaseSaved s :=
    snapshotPrefix_code _ _ _ _
  refine ⟨?_, ?_⟩
  · rw [← code]
    exact snapshotPrefix_pc _ .x2 256 (.inr rfl) grant 4 (by decide)
  · rw [← code]
    exact baseSnapshotStatus _ grant 4 (by decide)

private theorem advanceTo (pc base : Word) (off size next : Word) (atOffset : pc = base + off)
    (fits : off + size = next) : pc + size = base + next := by
  rw [atOffset, BitVec.add_assoc, fits]

private theorem mulPointersCursor (s : Arm64.State) :
    (mulPointers s).pc = (mulSaved s).pc + 12#64 ∧ (mulPointers s).status = (mulSaved s).status :=
  mulPointerCursor (mulSaved s)

private theorem mulNeutralCursor (s : Arm64.State) (grant : MulNeutralGrant s) :
    (mulNeutral s).pc = (mulBaseSaved s).pc + 64#64 ∧ (mulNeutral s).status = (mulBaseSaved s).status :=
  neutralCode_cursorStatus (mulBaseSaved s) grant

private theorem mulIndexStatus (s : Arm64.State) : (runDecoded mulIndexCode s).status = s.status := rfl

private theorem mulEnteredShape (s : Arm64.State) : mulEntered s = runDecoded mulIndexCode (mulNeutral s) := rfl

attribute [local irreducible] mulEntered mulNeutral

private theorem mulEnteredStatus (s : Arm64.State) : (mulEntered s).status = (mulNeutral s).status := by
  rw [mulEnteredShape]
  exact mulIndexStatus _

attribute [local irreducible] mulSaved mulPointers mulBaseSaved

set_option maxRecDepth 8192 in
theorem pointMul_entryPlacement (s : Arm64.State) (base : Word)
    (pc : s.pc = base) (live : s.status = .Running)
    (text : (pointMulProgram base).CodeLoaded s.mem) (grants : PointStartGrants s) :
    MulEntryPlacement base s := by
  have saved := mulSaveCursor s grants.frame
  have pointers := mulPointersCursor s
  have copied := baseSavedCursor s grants.table
  have initialized := mulNeutralCursor s grants.neutral
  have savedPC := saved.1.trans (congrArg (· + 32#64) pc)
  have pointersPC := pointers.1.trans (advanceTo _ _ 32#64 12#64 44#64 savedPC rfl)
  have copyPC := copied.1.trans (advanceTo _ _ 44#64 96#64 140#64 pointersPC rfl)
  have neutralPC := initialized.1.trans (advanceTo _ _ 140#64 64#64 204#64 copyPC rfl)
  have savedLive := saved.2.trans live
  have ptrLive := pointers.2.trans savedLive
  have copyLive := copied.2.trans ptrLive
  have neutralLive := initialized.2.trans copyLive
  exact ⟨pc, text, savedPC, savedLive, pointersPC, ptrLive, copyPC, copyLive, neutralPC, neutralLive,
    (mulEnteredStatus s).trans neutralLive⟩

theorem reboundPointMul_entry {base : Word} {s expanded : Arm64.State} {seed : Vector UInt8 32}
    (point : PointStart base s expanded seed)
    (text : (pointMulProgram (base + 2384#64)).CodeLoaded s.mem)
    (grants : PointStartGrants (rootMultiplyEntry expanded)) :
    MulEntryPlacement (base + 2384#64) (rootMultiplyEntry expanded) := by
  obtain ⟨_, native⟩ := point.path
  exact pointMul_entryPlacement (rootMultiplyEntry expanded) (base + 2384#64) point.pc point.live
    (native.keepsCode text) grants

end Crypto.Ed25519.PublicKey.ARM64.Rebound
