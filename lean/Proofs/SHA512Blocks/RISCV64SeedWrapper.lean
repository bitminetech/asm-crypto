import Proofs.SHA512Blocks.RISCV64SeedUpdate
import Proofs.SHA512Blocks.RISCV64SeedFinalFrame
import Proofs.SHA512Block.RISCV64SeedWrapperDecode
import Proofs.SHA512Block.RISCV64SeedInitCall

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave checkFragment decodeChunk execute)
open Crypto.SHA512Block.RISCV64
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.SHA512CallerRebindImage.RISCV64 (entry init)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase BorrowedSailTrace)

def wrapperFinalImage := (entry.drop 21).take 3
def wrapperFinalArgs : List Crypto.Poly1305.RISCV64.Op :=
  seedWrapperFinal.take 2 ++ [.core (.core (.jal 1#5 414#64))]

theorem wrapperParcels :
    entry.take 14 = seedWrapperSave ∧
      (entry.drop 14 |>.take 4) = seedWrapperInitImage ∧
      (entry.drop 18 |>.take 3) = seedWrapperUpdateImage ∧
      (entry.drop 24 |>.take 1) = seedWrapperStatusImage ∧
      entry.drop 25 = seedWrapperReturn ∧
      init = Crypto.SHA512.RISCV64Code := by decide +kernel

theorem finalArgsCheck :
    checkFragment wrapperFinalImage 0 wrapperFinalArgs = true ∧
      (wrapperFinalImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem finalArgsBound (s : RegisterMachine) (i : Nat) (profile : DecodeProfile s)
    (index : i < wrapperFinalImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk wrapperFinalImage s i := by
  have size : wrapperFinalImage.length = 3 := by decide
  rw [size] at index
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · sail_decode16 (0x850a#16) in s under profile as polyInstruction
      agrees ((fun i => decodeChunk wrapperFinalImage[i]!) 0)
  · sail_decode16 (0x85a6#16) in s under profile as polyInstruction
      agrees ((fun i => decodeChunk wrapperFinalImage[i]!) 1)
  · sail_decode32 (0x19e000ef#32) in s under profile as polyInstruction
      agrees ((fun i => decodeChunk wrapperFinalImage[i]!) 2)

def wrapperEntered (s : CPU) := execute (callerEnter 208) s
def initEntry (s : CPU) := execute seedWrapperInit (wrapperEntered s)
def initialized (s : CPU) := Crypto.SHA512.RISCV64.rvRun (initEntry s)
def updateEntry (s : CPU) := execute seedWrapperUpdate (initialized s)
def finalEntry (s : CPU) := execute wrapperFinalArgs (updated (updateEntry s))
def finalized (s : CPU) := finalReturned (finalEntry s)
def wrapperClosing (s : CPU) := execute seedFinalizeStatus (finalized s)
def wrapperReturned (s : CPU) := execute (callerLeave 208) (wrapperClosing s)

structure FixedWrapperPlacement (s : CPU) where
  save : Part seedWrapperSave (callerEnter 208) s
  prepareInit : Part seedWrapperInitImage seedWrapperInit (wrapperEntered s)
  init : SegmentAccess init Crypto.SHA512.rvOps (initEntry s) (initialized s)
  prepareUpdate : Part seedWrapperUpdateImage seedWrapperUpdate (initialized s)
  update : FixedUpdatePlacement (updateEntry s)
  prepareFinal : Part wrapperFinalImage wrapperFinalArgs (updated (updateEntry s))
  final : FixedFinalFrame (finalEntry s)
  status : Part seedWrapperStatusImage seedFinalizeStatus (finalized s)
  restore : Part seedWrapperReturn (callerLeave 208) (wrapperClosing s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem fixedWrapper_borrowed {scope : BorrowScope} (s : CPU) (inv : FixedWrapperPlacement s)
    (rights : ScopedPermissions scope s.mem) : BorrowedPhase scope.protected s (wrapperReturned s) := by
  have save : ScopedSeedPhase scope s (wrapperEntered s) :=
    ScopedSeedPhase.segment inv.save seedWrapper_save_checked.1 seedWrapper_save_checked.2 seedWrapperSave_decode
  have initArgs : ScopedSeedPhase scope (wrapperEntered s) (initEntry s) :=
    ScopedSeedPhase.segment inv.prepareInit seedWrapper_initArgs_checked.1 seedWrapper_initArgs_checked.2 seedWrapperInitArgs_decode
  have initBytes : Crypto.SHA512SeedImage.RISCV64.init = init := seedInit_image.trans wrapperParcels.2.2.2.2.2.symm
  have init : ScopedSeedPhase scope (initEntry s) (initialized s) :=
    seedInitCall_borrowed _ (initBytes.symm ▸ inv.init)
  have updateArgs : ScopedSeedPhase scope (initialized s) (updateEntry s) :=
    ScopedSeedPhase.segment inv.prepareUpdate seedWrapper_updateArgs_checked.1 seedWrapper_updateArgs_checked.2 seedWrapperUpdateArgs_decode
  have update : ScopedSeedPhase scope (updateEntry s) (updated (updateEntry s)) := fixedUpdate_borrowed _ inv.update
  have finalArgs : ScopedSeedPhase scope (updated (updateEntry s)) (finalEntry s) :=
    ScopedSeedPhase.segment inv.prepareFinal finalArgsCheck.1 finalArgsCheck.2 finalArgsBound
  have before := save.trans (initArgs.trans (init.trans (updateArgs.trans (update.trans finalArgs))))
  obtain ⟨a, opening⟩ := BorrowedPhase.fromSeed before rights
  have phaseRights := rights.preserved opening.permissions
  obtain ⟨b, final⟩ := fixedFinalFrame_borrowed (finalEntry s) inv.final phaseRights
  have status : ScopedSeedPhase scope (finalized s) (wrapperClosing s) :=
    ScopedSeedPhase.segment inv.status seedWrapper_status_checked.1 seedWrapper_status_checked.2 seedWrapperStatus_decode
  have restore : ScopedSeedPhase scope (wrapperClosing s) (wrapperReturned s) :=
    ScopedSeedPhase.segment inv.restore seedWrapper_leave_checked.1 seedWrapper_leave_checked.2 seedWrapperLeave_decode
  obtain ⟨c, finished⟩ := BorrowedPhase.fromSeed (status.trans restore) (phaseRights.preserved final.permissions)
  exact ⟨a ++ b ++ c, (opening.append final).append finished⟩

end Crypto.SHA512Blocks.RISCV64.Caller
