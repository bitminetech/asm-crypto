import Proofs.Ed25519PublicKey.ARM64CallerPointEntry
import Proofs.Ed25519PublicKey.ARM64MulNeutralTrace
import Proofs.Ed25519PublicKey.ARM64SnapshotTrace

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (enter_caller)
open Crypto.Reference.SHA512Block (Word)

structure PointStartGrants (s : Arm64.State) : Prop where
  frame : SnapshotFrameGrant s
  table : SnapshotSequenceGrant (mulPointers s) .x2 256
  neutral : MulNeutralGrant s

theorem publicKey_pointStartGrants {windows : Bool} {base : Word} {s : Arm64.State}
    (call : PublicKeyEntryCall windows base s) (entry : CallerPointEntry windows base s)
    (readBase : ∀ (i k : Fin 4), s.mem.canRead
      (base + 6128#64 + BitVec.ofNat 64 (32 * i.val) + BitVec.ofNat 64 (8 * k.val)) 8 = true) :
    PointStartGrants (publicKeyMultiplyEntry windows s) := by
  have frame := publicKey_mulFrameFromEntry entry.path entry.entrySP call.available call.aligned call.read call.stable call.write
  obtain ⟨table, neutral⟩ := publicKey_mulInitialGrantsFromEntry entry.path entry.entrySP entry.expandedPC
    call.available call.read call.stable call.write readBase frame
  exact ⟨frame, table, neutral⟩

private theorem mulSaveCursor (s : Arm64.State) (frame : SnapshotFrameGrant s) :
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

theorem publicKey_pointStartFromEntry {windows : Bool} {base : Word} {s : Arm64.State}
    (call : PublicKeyEntryCall windows base s) (entry : CallerPointEntry windows base s)
    (text : (pointMulProgram (base + 2352#64)).CodeLoaded s.mem)
    (readBase : ∀ (i k : Fin 4), s.mem.canRead
      (base + 6128#64 + BitVec.ofNat 64 (32 * i.val) + BitVec.ofNat 64 (8 * k.val)) 8 = true) :
    MulEntryPlacement (base + 2352#64) (publicKeyMultiplyEntry windows s) ∧
      PointStartGrants (publicKeyMultiplyEntry windows s) := by
  have grants := publicKey_pointStartGrants call entry readBase
  obtain ⟨_, native⟩ := entry.path
  exact ⟨pointMul_entryPlacement _ _ entry.entryPC entry.entryLive (native.keepsCode text) grants, grants⟩

end Crypto.Ed25519.PublicKey.ARM64
