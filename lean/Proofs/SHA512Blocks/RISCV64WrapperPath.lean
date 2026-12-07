import Proofs.SHA512Blocks.RISCV64SeedWrapper
import Proofs.SHA512Blocks.RISCV64UpdatePath
import Proofs.SHA512Blocks.RISCV64FinalPath

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU)
open Crypto.Baseline (BorrowScope)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave execute)
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512CallerRebindImage.RISCV64 (init)

def arbitraryUpdated (s : CPU) (length : Nat) := tailReturned (afterBlocks (updateEntry s)) (length % 128)
def arbitraryFinalEntry (s : CPU) (length : Nat) := execute wrapperFinalArgs (arbitraryUpdated s length)
def arbitraryFinalized (s : CPU) (length : Nat) := finalDone (arbitraryFinalEntry s length) length
def arbitraryClosing (s : CPU) (length : Nat) := execute seedFinalizeStatus (arbitraryFinalized s length)
def arbitraryDone (s : CPU) (length : Nat) := execute (callerLeave 208) (arbitraryClosing s length)

structure WrapperPlacement (s : CPU) (length : Nat) where
  save : Part seedWrapperSave (callerEnter 208) s
  prepareInit : Part seedWrapperInitImage seedWrapperInit (wrapperEntered s)
  init : SegmentAccess init Crypto.SHA512.rvOps (initEntry s) (initialized s)
  prepareUpdate : Part seedWrapperUpdateImage seedWrapperUpdate (initialized s)
  update : UpdatePlacement (updateEntry s) (length % 128)
  prepareFinal : Part wrapperFinalImage wrapperFinalArgs (arbitraryUpdated s length)
  final : FinalPlacement (arbitraryFinalEntry s length) length
  status : Part seedWrapperStatusImage seedFinalizeStatus (arbitraryFinalized s length)
  restore : Part seedWrapperReturn (callerLeave 208) (arbitraryClosing s length)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem wrapper_borrowed {scope : BorrowScope} {s : CPU} {length : Nat} (inv : WrapperPlacement s length)
    (rights : ScopedPermissions scope s.mem) : BorrowedPhase scope.protected s (arbitraryDone s length) := by
  have save : ScopedSeedPhase scope s (wrapperEntered s) :=
    ScopedSeedPhase.segment inv.save seedWrapper_save_checked.1 seedWrapper_save_checked.2 seedWrapperSave_decode
  have initArgs : ScopedSeedPhase scope (wrapperEntered s) (initEntry s) :=
    ScopedSeedPhase.segment inv.prepareInit seedWrapper_initArgs_checked.1 seedWrapper_initArgs_checked.2 seedWrapperInitArgs_decode
  have initBytes : Crypto.SHA512SeedImage.RISCV64.init = init := seedInit_image.trans wrapperParcels.2.2.2.2.2.symm
  have initPath : ScopedSeedPhase scope (initEntry s) (initialized s) :=
    seedInitCall_borrowed _ (initBytes.symm ▸ inv.init)
  have updateArgs : ScopedSeedPhase scope (initialized s) (updateEntry s) :=
    ScopedSeedPhase.segment inv.prepareUpdate seedWrapper_updateArgs_checked.1 seedWrapper_updateArgs_checked.2 seedWrapperUpdateArgs_decode
  have prelude := save.trans (initArgs.trans (initPath.trans updateArgs))
  obtain ⟨a, first⟩ := BorrowedPhase.fromSeed prelude rights
  have ready := rights.preserved first.permissions
  obtain ⟨b, updated⟩ := update_borrowed inv.update ready
  have finalArgs : ScopedSeedPhase scope (arbitraryUpdated s length) (arbitraryFinalEntry s length) :=
    ScopedSeedPhase.segment inv.prepareFinal finalArgsCheck.1 finalArgsCheck.2 finalArgsBound
  have updatedRights := ready.preserved updated.permissions
  obtain ⟨c, beforeFinal⟩ := BorrowedPhase.fromSeed finalArgs updatedRights
  have finalRights := updatedRights.preserved beforeFinal.permissions
  obtain ⟨d, final⟩ := final_borrowed inv.final finalRights
  have status : ScopedSeedPhase scope (arbitraryFinalized s length) (arbitraryClosing s length) :=
    ScopedSeedPhase.segment inv.status seedWrapper_status_checked.1 seedWrapper_status_checked.2 seedWrapperStatus_decode
  have restore : ScopedSeedPhase scope (arbitraryClosing s length) (arbitraryDone s length) :=
    ScopedSeedPhase.segment inv.restore seedWrapper_leave_checked.1 seedWrapper_leave_checked.2 seedWrapperLeave_decode
  obtain ⟨e, finish⟩ := BorrowedPhase.fromSeed (status.trans restore) (finalRights.preserved final.permissions)
  exact ⟨a ++ b ++ c ++ d ++ e, (((first.append updated).append beforeFinal).append final).append finish⟩

end Crypto.SHA512Blocks.RISCV64.Caller
