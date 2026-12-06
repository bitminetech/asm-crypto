import Proofs.Ed25519PublicKey.ARM64MulEntryGeometry
import Proofs.Ed25519PublicKey.ARM64MulFootprint
import Proofs.Ed25519PublicKey.ARM64MulScalarPointer
import Proofs.Ed25519PublicKey.ARM64PublicKeyCallArgs

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.Ed25519.PublicKey (basePoint)

attribute [local irreducible] publicKeyExpanded publicKeyMultiplyEntry publicKeyExpandEntry
  mulAdded mulPrefix mulEntered

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKey_scalarBinding {windows base s} (path : PublicKeyPlacement windows base s)
    (frame : SnapshotFrameGrant (publicKeyMultiplyEntry windows s))
    (baseCopy : SnapshotSequenceGrant (mulPointers (publicKeyMultiplyEntry windows s)) .x2 256)
    (neutralGrants : MulNeutralGrant (publicKeyMultiplyEntry windows s))
    (rounds : ∀ i < 256, MulRoundResources (mulPrefix (publicKeyMultiplyEntry windows s) i)) :
    ∀ i < 256, ∀ j : Fin 32,
      let loopState := mulAdded (mulPrefix (publicKeyMultiplyEntry windows s) i)
      loopState.mem.read8 (loopState.readReg64 .x20 + BitVec.ofNat 64 j.val) =
        (publicKeyExpanded windows s).mem.read8 ((publicKeyExpandEntry s).readReg64 .x0 + BitVec.ofNat 64 j.val) := by
  let entry := publicKeyMultiplyEntry windows s
  have expanded :
      (publicKeyExpanded windows s).sp = (publicKeyExpandEntry s).sp := by
    unfold publicKeyExpanded
    exact (expand_abi windows (publicKeyExpandEntry s) path.expand.tailFrame).stack
  have hashDst : (publicKeyExpanded windows s).sp = (publicKeyExpandEntry s).readReg64 .x0 :=
    expanded.trans ((publicKeyExpand_arguments s).2.2.2.1.trans (publicKeyExpand_arguments s).2.1.symm)
  have entered := mulEntered_geometry entry frame baseCopy neutralGrants
  have args := publicKeyMultiply_arguments windows s
  have entrySP : entry.sp = (publicKeyExpanded windows s).sp := args.2.2.2.2.1
  have scalar : (mulEntered entry).readReg64 .x20 = entry.sp :=
    entered.2.2.trans (args.2.1.trans entrySP.symm)
  intro i fits j
  let mid := mulPrefix entry i
  let loopState := mulAdded mid
  let p := entry.sp + BitVec.ofNat 64 j.val
  let off := 480 + j.val
  have pointer : loopState.readReg64 .x20 = entry.sp :=
    (mulAdded_keepsScalar (path.mul.round ⟨i, fits⟩) (rounds i fits)).trans
      ((mulPrefix_keepsScalar path.mul rounds i (by omega)).trans scalar)
  have position : p = (mulEntered entry).sp + BitVec.ofNat 64 off := by
    dsimp only [p, off]
    rw [entered.1, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have before := mulPrefix_keepsAbove path.mul rounds i (by omega) off (by unfold off; omega)
    (by unfold off; have := j.isLt; omega)
  have after := mulAdded_keepsAbove (path.mul.round ⟨i, fits⟩) (rounds i fits)
    off (by unfold off; omega) (by unfold off; have := j.isLt; omega)
  have beforeCell : mid.mem.cells p = (mulEntered entry).mem.cells p := by
    rw [position]
    exact before.2
  have afterCell : loopState.mem.cells p = mid.mem.cells p := by
    rw [position, ← before.1]
    exact after
  have initialCell : (mulEntered entry).mem.cells p = entry.mem.cells p :=
    mulEntered_keepsAbove entry frame baseCopy neutralGrants j.val (by have := j.isLt; omega)
  have outer : entry.mem = (publicKeyExpanded windows s).mem := args.2.2.2.2.2
  change loopState.mem.read8 (loopState.readReg64 .x20 + BitVec.ofNat 64 j.val) = _
  rw [pointer, ← hashDst, ← entrySP, ← outer]
  exact read8_of_cell p (afterCell.trans (beforeCell.trans initialCell))

end Crypto.Ed25519.PublicKey.ARM64
