import Proofs.SHA512Block.RISCV64BorrowedSHA
import Proofs.SHA512Block.RISCV64SeedWrapper
import Proofs.SHA512Block.RISCV64SeedWrapperDecode

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64
open Crypto.RISCV64.SailPort

structure SeedWrapperPlacement (s : CPU) where
  init : SegmentAccess Crypto.SHA512SeedImage.RISCV64.init Crypto.SHA512.rvOps
    (seedWrapperInitEntry s) (seedWrapperInitReturn s)
  update : SeedUpdateCallPlacement (seedWrapperUpdateEntry s)
  final : SeedFinalizeCallPlacement (seedWrapperFinalEntry s)
  save : SegmentAccess seedWrapperSave (callerEnter 208) s (seedWrapperEntered s)
  initArgs : SegmentAccess seedWrapperInitImage seedWrapperInit (seedWrapperEntered s) (seedWrapperInitEntry s)
  updateArgs : SegmentAccess seedWrapperUpdateImage seedWrapperUpdate (seedWrapperInitReturn s) (seedWrapperUpdateEntry s)
  finalArgs : SegmentAccess seedWrapperFinalImage seedWrapperFinal (seedWrapperUpdateReturn s) (seedWrapperFinalEntry s)
  status : SegmentAccess seedWrapperStatusImage seedFinalizeStatus (seedWrapperFinalReturn s) (seedWrapperReturning s)
  leave : SegmentAccess seedWrapperReturn (callerLeave 208) (seedWrapperReturning s) (seedWrapperReturned s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem seedWrapper_sail (s : CPU) (seed : Vector UInt8 32)
    (inv : SeedWrapperCallInputs s seed) (place : SeedWrapperPlacement s) :
    SeedPhase s (seedWrapperReturned s) := by
  have save : SeedPhase s (seedWrapperEntered s) :=
    SeedPhase.segment place.save seedWrapper_save_checked.1 seedWrapper_save_checked.2 seedWrapperSave_decode
  have initArgs : SeedPhase (seedWrapperEntered s) (seedWrapperInitEntry s) :=
    SeedPhase.segment place.initArgs seedWrapper_initArgs_checked.1 seedWrapper_initArgs_checked.2 seedWrapperInitArgs_decode
  have updateArgs : SeedPhase (seedWrapperInitReturn s) (seedWrapperUpdateEntry s) :=
    SeedPhase.segment place.updateArgs seedWrapper_updateArgs_checked.1 seedWrapper_updateArgs_checked.2 seedWrapperUpdateArgs_decode
  have finalArgs : SeedPhase (seedWrapperUpdateReturn s) (seedWrapperFinalEntry s) :=
    SeedPhase.segment place.finalArgs seedWrapper_finalArgs_checked.1 seedWrapper_finalArgs_checked.2 seedWrapperFinalArgs_decode
  have status : SeedPhase (seedWrapperFinalReturn s) (seedWrapperReturning s) :=
    SeedPhase.segment place.status seedWrapper_status_checked.1 seedWrapper_status_checked.2 seedWrapperStatus_decode
  have leave : SeedPhase (seedWrapperReturning s) (seedWrapperReturned s) :=
    SeedPhase.segment place.leave seedWrapper_leave_checked.1 seedWrapper_leave_checked.2 seedWrapperLeave_decode
  exact save.trans (initArgs.trans ((seedInitCall_sail _ place.init).trans
    (updateArgs.trans ((seedUpdateCall_sail _ place.update).trans
      (finalArgs.trans ((seedFinalizeCall_sail _ seed inv.final place.final).trans (status.trans leave)))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem seedWrapper_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU) (seed : Vector UInt8 32)
    (inv : SeedWrapperCallInputs s seed) (place : SeedWrapperPlacement s) :
    ScopedSeedPhase scope s (seedWrapperReturned s) := by
  have save : ScopedSeedPhase scope s (seedWrapperEntered s) :=
    ScopedSeedPhase.segment place.save seedWrapper_save_checked.1 seedWrapper_save_checked.2 seedWrapperSave_decode
  have initArgs : ScopedSeedPhase scope (seedWrapperEntered s) (seedWrapperInitEntry s) :=
    ScopedSeedPhase.segment place.initArgs seedWrapper_initArgs_checked.1 seedWrapper_initArgs_checked.2 seedWrapperInitArgs_decode
  have updateArgs : ScopedSeedPhase scope (seedWrapperInitReturn s) (seedWrapperUpdateEntry s) :=
    ScopedSeedPhase.segment place.updateArgs seedWrapper_updateArgs_checked.1 seedWrapper_updateArgs_checked.2 seedWrapperUpdateArgs_decode
  have finalArgs : ScopedSeedPhase scope (seedWrapperUpdateReturn s) (seedWrapperFinalEntry s) :=
    ScopedSeedPhase.segment place.finalArgs seedWrapper_finalArgs_checked.1 seedWrapper_finalArgs_checked.2 seedWrapperFinalArgs_decode
  have status : ScopedSeedPhase scope (seedWrapperFinalReturn s) (seedWrapperReturning s) :=
    ScopedSeedPhase.segment place.status seedWrapper_status_checked.1 seedWrapper_status_checked.2 seedWrapperStatus_decode
  have leave : ScopedSeedPhase scope (seedWrapperReturning s) (seedWrapperReturned s) :=
    ScopedSeedPhase.segment place.leave seedWrapper_leave_checked.1 seedWrapper_leave_checked.2 seedWrapperLeave_decode
  exact save.trans (initArgs.trans ((seedInitCall_borrowed _ place.init).trans
    (updateArgs.trans ((seedUpdateCall_borrowed _ place.update).trans
      (finalArgs.trans ((seedFinalizeCall_borrowed _ seed inv.final place.final).trans (status.trans leave)))))))

end Crypto.SHA512Block.RISCV64
