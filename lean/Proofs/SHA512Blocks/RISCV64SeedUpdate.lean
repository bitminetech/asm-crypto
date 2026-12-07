import Models.SHA512CallerRebindImage
import Proofs.SHA512Block.RISCV64SeedUpdateCallSail

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave checkFragment decodeChunk execute)
open Crypto.SHA512Block.RISCV64
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Crypto.SHA512CallerRebindImage.RISCV64 (update)

def updateDescriptorCode : List Crypto.Poly1305.RISCV64.Op :=
  seedUpdateInitial.take 8 ++ [Crypto.SHA512Block.RISCV64.scalar (.branch .eq 19 0 82#64) 4]

def skipBlocksCode : List Crypto.Poly1305.RISCV64.Op :=
  seedUpdateCheckBlocks.take 1 ++ [Crypto.SHA512Block.RISCV64.scalar (.branch .eq 12 0 20#64) 2]

def updateDescriptorImage := (update.drop 14).take 9
def skipBlocksImage := (update.drop 48).take 2

theorem updateParcels :
    update.take 14 = seedUpdateSaveImage ∧
      (update.drop 57 |>.take 2) = seedUpdateCopySetupImage ∧
      (update.drop 59 |>.take 1) = seedCopyGuardImage ∧
      (update.drop 60 |>.take 6) = seedCopyMoveImage ∧
      (update.drop 66 |>.take 1) = seedUpdateStatusImage ∧
      (update.drop 67 |>.take 15) = seedUpdateReturnImage := by decide +kernel

theorem updateDescriptorChecked :
    checkFragment updateDescriptorImage 0 updateDescriptorCode = true ∧
      (updateDescriptorImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem updateDescriptorBound (s : RegisterMachine) (i : Nat) (profile : DecodeProfile s)
    (index : i < updateDescriptorImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk updateDescriptorImage s i := by
  have size : updateDescriptorImage.length = 9 := by decide
  rw [size] at index
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · sail_decode16 (0x842a#16) in s under profile as polyInstruction
      agrees ((fun i => decodeChunk updateDescriptorImage[i]!) 0)
  · sail_decode32 (0x85b283#32) in s under profile as polyInstruction
      agrees ((fun i => decodeChunk updateDescriptorImage[i]!) 1)
  · sail_decode32 (0x105b903#32) in s under profile as polyInstruction
      agrees ((fun i => decodeChunk updateDescriptorImage[i]!) 2)
  · sail_decode32 (0x5584b3#32) in s under profile as polyInstruction
      agrees ((fun i => decodeChunk updateDescriptorImage[i]!) 3)
  · sail_decode32 (0x4043283#32) in s under profile as polyInstruction
      agrees ((fun i => decodeChunk updateDescriptorImage[i]!) 4)
  · sail_decode32 (0x7f2f993#32) in s under profile as polyInstruction
      agrees ((fun i => decodeChunk updateDescriptorImage[i]!) 5)
  · sail_decode16 (0x92ca#16) in s under profile as polyInstruction
      agrees ((fun i => decodeChunk updateDescriptorImage[i]!) 6)
  · sail_decode32 (0x4543023#32) in s under profile as polyInstruction
      agrees ((fun i => decodeChunk updateDescriptorImage[i]!) 7)
  · sail_decode32 (0x4098963#32) in s under profile as polyInstruction
      agrees ((fun i => decodeChunk updateDescriptorImage[i]!) 8)

theorem skipBlocksChecked :
    checkFragment skipBlocksImage 0 skipBlocksCode = true ∧
      (skipBlocksImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem skipBlocksBound (s : RegisterMachine) (i : Nat) (profile : DecodeProfile s)
    (index : i < skipBlocksImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk skipBlocksImage s i := by
  have size : skipBlocksImage.length = 2 := by decide
  rw [size] at index
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · sail_decode32 (0x795613#32) in s under profile as polyInstruction
      agrees ((fun i => decodeChunk skipBlocksImage[i]!) 0)
  · sail_decode16 (0xca11#16) in s under profile as polyInstruction
      agrees ((fun i => decodeChunk skipBlocksImage[i]!) 1)

def described (s : CPU) := execute updateDescriptorCode (seedUpdateEntered s)
def gated (s : CPU) := execute skipBlocksCode (described s)
def copyStart (s : CPU) := execute seedUpdateCopySetup (gated s)
def copyEnd (s : CPU) := seedCopyAfterGuard (runSeedCopy (copyStart s) 32)
def updateClosing (s : CPU) := execute seedFinalizeStatus (copyEnd s)
def updated (s : CPU) := execute (callerLeave 0) (updateClosing s)

private abbrev UpdatePart (image : List (Array UInt8)) (code : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :=
  SegmentAccess image code s (execute code s)

structure FixedUpdatePlacement (s : CPU) where
  save : UpdatePart seedUpdateSaveImage (callerEnter 0) s
  descriptor : UpdatePart updateDescriptorImage updateDescriptorCode (seedUpdateEntered s)
  blocks : UpdatePart skipBlocksImage skipBlocksCode (described s)
  copySetup : UpdatePart seedUpdateCopySetupImage seedUpdateCopySetup (gated s)
  copy : SeedCopyPlacement (copyStart s)
  status : UpdatePart seedUpdateStatusImage seedFinalizeStatus (copyEnd s)
  restore : UpdatePart seedUpdateReturnImage (callerLeave 0) (updateClosing s)

private theorem copy_guard {scope : BorrowScope} {s : CPU} (inv : SeedCopyPlacement s) (n : Fin 33) :
    ScopedSeedPhase scope (runSeedCopy s n.val) (seedCopyAfterGuard (runSeedCopy s n.val)) :=
  ScopedSeedPhase.segment (inv.guard n) copyGuard_checked.1 copyGuard_checked.2 copyGuard_decode

attribute [local irreducible] execute runSeedCopy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem fixedUpdate_borrowed {scope : BorrowScope} (s : CPU) (inv : FixedUpdatePlacement s) :
    ScopedSeedPhase scope s (updated s) := by
  have save : ScopedSeedPhase scope s (seedUpdateEntered s) :=
    ScopedSeedPhase.segment inv.save save_checked.1 save_checked.2 seedUpdateSave_decode
  have descriptor : ScopedSeedPhase scope (seedUpdateEntered s) (described s) :=
    ScopedSeedPhase.segment inv.descriptor updateDescriptorChecked.1 updateDescriptorChecked.2 updateDescriptorBound
  have blocks : ScopedSeedPhase scope (described s) (gated s) :=
    ScopedSeedPhase.segment inv.blocks skipBlocksChecked.1 skipBlocksChecked.2 skipBlocksBound
  have setup : ScopedSeedPhase scope (gated s) (copyStart s) :=
    ScopedSeedPhase.segment inv.copySetup copySetup_checked.1 copySetup_checked.2 copySetup_decode
  have copy := seedCopyPrefix_borrowed (scope := scope) (copyStart s) 32 (by decide) inv.copy
  have copied : ScopedSeedPhase scope (runSeedCopy (copyStart s) 32) (copyEnd s) :=
    copy_guard inv.copy ⟨32, by decide⟩
  have status : ScopedSeedPhase scope (copyEnd s) (updateClosing s) :=
    ScopedSeedPhase.segment inv.status status_checked.1 status_checked.2 seedUpdateStatus_decode
  have restore : ScopedSeedPhase scope (updateClosing s) (updated s) :=
    ScopedSeedPhase.segment inv.restore tail_checked.1 tail_checked.2 seedUpdateTail_decode
  exact save.trans (descriptor.trans (blocks.trans (setup.trans (copy.trans (copied.trans (status.trans restore))))))

end Crypto.SHA512Blocks.RISCV64.Caller
