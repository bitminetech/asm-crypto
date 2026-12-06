import Proofs.SHA512Block.RISCV64BorrowedSHA
import Proofs.SHA512Block.RISCV64SeedWrapper
import Proofs.SHA512Block.SailSHA512SeedWrapperSaveDecode
import Proofs.SHA512Block.SailSHA512SeedWrapperInitDecode
import Proofs.SHA512Block.SailSHA512SeedWrapperUpdateDecode
import Proofs.SHA512Block.SailSHA512SeedWrapperFinalDecode
import Proofs.SHA512Block.SailSHA512SeedWrapperStatusDecode
import Proofs.SHA512Block.SailSHA512SeedWrapperReturnDecode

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

private theorem save_checked :
    checkFragment seedWrapperSave 0 (callerEnter 208) = true ∧
      (seedWrapperSave.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem seedWrapperSave_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < seedWrapperSave.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk seedWrapperSave m n := by
  apply sha512seedwrappersaveDecodeAtStarts m profile
  have indexes : List.range seedWrapperSave.length = checkedSHA512SeedWrapperSaveStarts :=
    Option.some.inj sha512seedwrappersaveDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private theorem initArgs_checked :
    checkFragment seedWrapperInitImage 0 seedWrapperInit = true ∧
      (seedWrapperInitImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem seedWrapperInitArgs_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < seedWrapperInitImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk seedWrapperInitImage m n := by
  apply sha512seedwrapperinitDecodeAtStarts m profile
  have indexes : List.range seedWrapperInitImage.length = checkedSHA512SeedWrapperInitStarts :=
    Option.some.inj sha512seedwrapperinitDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private theorem updateArgs_checked :
    checkFragment seedWrapperUpdateImage 0 seedWrapperUpdate = true ∧
      (seedWrapperUpdateImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem seedWrapperUpdateArgs_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < seedWrapperUpdateImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk seedWrapperUpdateImage m n := by
  apply sha512seedwrapperupdateDecodeAtStarts m profile
  have indexes : List.range seedWrapperUpdateImage.length = checkedSHA512SeedWrapperUpdateStarts :=
    Option.some.inj sha512seedwrapperupdateDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private theorem finalArgs_checked :
    checkFragment seedWrapperFinalImage 0 seedWrapperFinal = true ∧
      (seedWrapperFinalImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem seedWrapperFinalArgs_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < seedWrapperFinalImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk seedWrapperFinalImage m n := by
  apply sha512seedwrapperfinalDecodeAtStarts m profile
  have indexes : List.range seedWrapperFinalImage.length = checkedSHA512SeedWrapperFinalStarts :=
    Option.some.inj sha512seedwrapperfinalDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private theorem status_checked :
    checkFragment seedWrapperStatusImage 0 seedFinalizeStatus = true ∧
      (seedWrapperStatusImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem seedWrapperStatus_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < seedWrapperStatusImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk seedWrapperStatusImage m n := by
  apply sha512seedwrapperstatusDecodeAtStarts m profile
  have indexes : List.range seedWrapperStatusImage.length = checkedSHA512SeedWrapperStatusStarts :=
    Option.some.inj sha512seedwrapperstatusDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private theorem leave_checked :
    checkFragment seedWrapperReturn 0 (callerLeave 208) = true ∧
      (seedWrapperReturn.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem seedWrapperLeave_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < seedWrapperReturn.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk seedWrapperReturn m n := by
  apply sha512seedwrapperreturnDecodeAtStarts m profile
  have indexes : List.range seedWrapperReturn.length = checkedSHA512SeedWrapperReturnStarts :=
    Option.some.inj sha512seedwrapperreturnDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem seedWrapper_sail (s : CPU) (seed : Vector UInt8 32)
    (inv : SeedWrapperCallInputs s seed) (place : SeedWrapperPlacement s) :
    SeedPhase s (seedWrapperReturned s) := by
  have save : SeedPhase s (seedWrapperEntered s) :=
    SeedPhase.segment place.save save_checked.1 save_checked.2 seedWrapperSave_decode
  have initArgs : SeedPhase (seedWrapperEntered s) (seedWrapperInitEntry s) :=
    SeedPhase.segment place.initArgs initArgs_checked.1 initArgs_checked.2 seedWrapperInitArgs_decode
  have updateArgs : SeedPhase (seedWrapperInitReturn s) (seedWrapperUpdateEntry s) :=
    SeedPhase.segment place.updateArgs updateArgs_checked.1 updateArgs_checked.2 seedWrapperUpdateArgs_decode
  have finalArgs : SeedPhase (seedWrapperUpdateReturn s) (seedWrapperFinalEntry s) :=
    SeedPhase.segment place.finalArgs finalArgs_checked.1 finalArgs_checked.2 seedWrapperFinalArgs_decode
  have status : SeedPhase (seedWrapperFinalReturn s) (seedWrapperReturning s) :=
    SeedPhase.segment place.status status_checked.1 status_checked.2 seedWrapperStatus_decode
  have leave : SeedPhase (seedWrapperReturning s) (seedWrapperReturned s) :=
    SeedPhase.segment place.leave leave_checked.1 leave_checked.2 seedWrapperLeave_decode
  exact save.trans (initArgs.trans ((seedInitCall_sail _ place.init).trans
    (updateArgs.trans ((seedUpdateCall_sail _ place.update).trans
      (finalArgs.trans ((seedFinalizeCall_sail _ seed inv.final place.final).trans (status.trans leave)))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem seedWrapper_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU) (seed : Vector UInt8 32)
    (inv : SeedWrapperCallInputs s seed) (place : SeedWrapperPlacement s) :
    ScopedSeedPhase scope s (seedWrapperReturned s) := by
  have save : ScopedSeedPhase scope s (seedWrapperEntered s) :=
    ScopedSeedPhase.segment place.save save_checked.1 save_checked.2 seedWrapperSave_decode
  have initArgs : ScopedSeedPhase scope (seedWrapperEntered s) (seedWrapperInitEntry s) :=
    ScopedSeedPhase.segment place.initArgs initArgs_checked.1 initArgs_checked.2 seedWrapperInitArgs_decode
  have updateArgs : ScopedSeedPhase scope (seedWrapperInitReturn s) (seedWrapperUpdateEntry s) :=
    ScopedSeedPhase.segment place.updateArgs updateArgs_checked.1 updateArgs_checked.2 seedWrapperUpdateArgs_decode
  have finalArgs : ScopedSeedPhase scope (seedWrapperUpdateReturn s) (seedWrapperFinalEntry s) :=
    ScopedSeedPhase.segment place.finalArgs finalArgs_checked.1 finalArgs_checked.2 seedWrapperFinalArgs_decode
  have status : ScopedSeedPhase scope (seedWrapperFinalReturn s) (seedWrapperReturning s) :=
    ScopedSeedPhase.segment place.status status_checked.1 status_checked.2 seedWrapperStatus_decode
  have leave : ScopedSeedPhase scope (seedWrapperReturning s) (seedWrapperReturned s) :=
    ScopedSeedPhase.segment place.leave leave_checked.1 leave_checked.2 seedWrapperLeave_decode
  exact save.trans (initArgs.trans ((seedInitCall_borrowed _ place.init).trans
    (updateArgs.trans ((seedUpdateCall_borrowed _ place.update).trans
      (finalArgs.trans ((seedFinalizeCall_borrowed _ seed inv.final place.final).trans (status.trans leave)))))))

end Crypto.SHA512Block.RISCV64
