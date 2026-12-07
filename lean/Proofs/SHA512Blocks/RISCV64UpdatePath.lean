import Proofs.SHA512Blocks.RISCV64UpdateDispatch
import Proofs.SHA512Blocks.RISCV64UpdateTail
import Proofs.SHA512Blocks.RISCV64Subcall
import Proofs.Ed25519PublicKey.RISCV64BorrowedSHA

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op callerEnter checkFragment decodeChunk execute)
open Crypto.SHA512Block.RISCV64
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase)
open Crypto.SHA512CallerRebindImage.RISCV64 (update)

def fullBuffersImage := (update.drop 50).take 4
def fullBuffersCode : List Op :=
  [scalar (.add 10 0 8) 2, scalar (.add 11 0 9) 2, scalar (.slli 5 12 7#6) 4, scalar (.add 9 9 5) 2]

theorem fullBuffersCheck :
    checkFragment fullBuffersImage 0 fullBuffersCode = true ∧
      (fullBuffersImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem fullBuffersDecode (s : RegisterMachine) (i : Nat) (profile : DecodeProfile s)
    (index : i < fullBuffersImage.length) : ChunkImageDecodeAt polyInstruction decodeChunk fullBuffersImage s i := by
  have size : fullBuffersImage.length = 4 := by decide
  rw [size] at index
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · sail_decode16 (0x8522#16) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk fullBuffersImage[j]!) 0)
  · sail_decode16 (0x85a6#16) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk fullBuffersImage[j]!) 1)
  · sail_decode32 (0x761293#32) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk fullBuffersImage[j]!) 2)
  · sail_decode16 (0x9496#16) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk fullBuffersImage[j]!) 3)

def fullPrepared (s : CPU) := execute fullBuffersCode (gated s)
def fullEntry (s : CPU) := directEntry (fullPrepared s)
def fullCount (s : CPU) := (gated s).reg 12#5

def afterBlocks (s : CPU) :=
  if fullCount s = 0#64 then gated s else returned (fullEntry s) (fullCount s).toNat

structure FullUpdatePlacement (s : CPU) where
  buffers : SegmentAccess fullBuffersImage fullBuffersCode (gated s) (fullPrepared s)
  dispatch : SegmentAccess directCallImage directCallCode (fullPrepared s) (fullEntry s)
  compression : Subcall (fullEntry s) (fullCount s)

structure UpdatePlacement (s : CPU) (tail : Nat) where
  save : SegmentAccess seedUpdateSaveImage (callerEnter 0) s (seedUpdateEntered s)
  descriptor : SegmentAccess updateDescriptorImage updateDescriptorCode (seedUpdateEntered s) (described s)
  gate : SegmentAccess skipBlocksImage skipBlocksCode (described s) (gated s)
  full : fullCount s ≠ 0#64 → FullUpdatePlacement s
  tailCopy : UpdateTailPlacement (afterBlocks s) tail

theorem fullDispatch_borrowed {scope : BorrowScope} {s : CPU}
    (buffers : SegmentAccess fullBuffersImage fullBuffersCode (gated s) (fullPrepared s))
    (dispatch : SegmentAccess directCallImage directCallCode (fullPrepared s) (fullEntry s)) :
    ScopedSeedPhase scope (gated s) (fullEntry s) :=
  (ScopedSeedPhase.segment buffers fullBuffersCheck.1 fullBuffersCheck.2 fullBuffersDecode).trans
    (directCall_borrowed _ dispatch)

set_option maxRecDepth 8192 in
private theorem updateFull_borrowed {scope : BorrowScope} {s : CPU} (inv : FullUpdatePlacement s)
    (rights : ScopedPermissions scope (gated s).mem) :
    BorrowedPhase scope.protected (gated s) (returned (fullEntry s) (fullCount s).toNat) := by
  obtain ⟨first, setup⟩ := BorrowedPhase.fromSeed (fullDispatch_borrowed inv.buffers inv.dispatch) rights
  have ready := rights.preserved setup.permissions
  obtain ⟨tail, compression, _, _⟩ :=
    inv.compression.publicTrace inv.compression ready ready ⟨rfl, fun _ _ => rfl⟩
  exact ⟨first ++ tail, setup.append compression⟩

set_option maxRecDepth 8192 in
theorem update_borrowed {scope : BorrowScope} {s : CPU} {tail : Nat} (inv : UpdatePlacement s tail)
    (rights : ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (tailReturned (afterBlocks s) tail) := by
  have save : ScopedSeedPhase scope s (seedUpdateEntered s) :=
    ScopedSeedPhase.segment inv.save save_checked.1 save_checked.2 seedUpdateSave_decode
  have desc : ScopedSeedPhase scope (seedUpdateEntered s) (described s) :=
    ScopedSeedPhase.segment inv.descriptor updateDescriptorChecked.1 updateDescriptorChecked.2 updateDescriptorBound
  have gate : ScopedSeedPhase scope (described s) (gated s) :=
    ScopedSeedPhase.segment inv.gate skipBlocksChecked.1 skipBlocksChecked.2 skipBlocksBound
  obtain ⟨e, setup⟩ := BorrowedPhase.fromSeed (save.trans (desc.trans gate)) rights
  have gateRights := rights.preserved setup.permissions
  have blocks : BorrowedPhase scope.protected (gated s) (afterBlocks s) := by
    by_cases empty : fullCount s = 0#64
    · rw [afterBlocks, if_pos empty]
      exact BorrowedPhase.fromSeed (ScopedSeedPhase.refl scope (gated s)) gateRights
    · rw [afterBlocks, if_neg empty]
      exact updateFull_borrowed (inv.full empty) gateRights
  obtain ⟨f, main⟩ := blocks
  have tailRights := gateRights.preserved main.permissions
  obtain ⟨g, close⟩ := BorrowedPhase.fromSeed (updateTail_borrowed inv.tailCopy) tailRights
  exact ⟨e ++ f ++ g, (setup.append main).append close⟩

end Crypto.SHA512Blocks.RISCV64.Caller
