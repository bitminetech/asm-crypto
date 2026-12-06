import Proofs.SHA512Block.RISCV64BorrowedSHA
import Proofs.SHA512Block.RISCV64SeedUpdateCallImages
import Proofs.SHA512Block.RISCV64SeedSailPhases
import Proofs.SHA512Block.SailSHA512SeedUpdateSaveDecode
import Proofs.SHA512Block.SailSHA512SeedUpdateStatusDecode
import Proofs.SHA512Block.SailSHA512SeedUpdateReturnDecode

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64
open Crypto.RISCV64.SailPort

structure SeedUpdateCallPlacement (s : CPU) where
  save : SegmentAccess seedUpdateSaveImage (callerEnter 0) s (seedUpdateEntered s)
  body : SeedUpdatePlacement (seedUpdateEntered s)
  status : SegmentAccess seedUpdateStatusImage seedFinalizeStatus (seedUpdateBody s) (seedUpdateReturning s)
  tail : SegmentAccess seedUpdateReturnImage (callerLeave 0) (seedUpdateReturning s) (seedUpdateReturned s)

private theorem save_checked :
    checkFragment seedUpdateSaveImage 0 (callerEnter 0) = true ∧
      (seedUpdateSaveImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem seedUpdateSave_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < seedUpdateSaveImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk seedUpdateSaveImage m n := by
  apply sha512seedupdatesaveDecodeAtStarts m profile
  have indexes : List.range seedUpdateSaveImage.length = checkedSHA512SeedUpdateSaveStarts :=
    Option.some.inj sha512seedupdatesaveDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private theorem status_checked :
    checkFragment seedUpdateStatusImage 0 seedFinalizeStatus = true ∧
      (seedUpdateStatusImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem seedUpdateStatus_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < seedUpdateStatusImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk seedUpdateStatusImage m n := by
  apply sha512seedupdatestatusDecodeAtStarts m profile
  have indexes : List.range seedUpdateStatusImage.length = checkedSHA512SeedUpdateStatusStarts :=
    Option.some.inj sha512seedupdatestatusDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private theorem tail_checked :
    checkFragment seedUpdateReturnImage 0 (callerLeave 0) = true ∧
      (seedUpdateReturnImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem seedUpdateTail_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < seedUpdateReturnImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk seedUpdateReturnImage m n := by
  apply sha512seedupdatereturnDecodeAtStarts m profile
  have indexes : List.range seedUpdateReturnImage.length = checkedSHA512SeedUpdateReturnStarts :=
    Option.some.inj sha512seedupdatereturnDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

private theorem updateBody_phase (s : CPU) (place : SeedUpdatePlacement (seedUpdateEntered s)) :
    SeedPhase (seedUpdateEntered s) (seedUpdateBody s) := by
  intro m board view
  obtain ⟨events, out, ran, agrees, system⟩ := seedUpdate_sail _ place board view
  exact ⟨events, out, ran.toSeedRun, agrees, system⟩

set_option maxRecDepth 8192 in
theorem seedUpdateCall_sail (s : CPU) (place : SeedUpdateCallPlacement s) :
    SeedPhase s (seedUpdateReturned s) :=
  (SeedPhase.segment place.save save_checked.1 save_checked.2 seedUpdateSave_decode).trans
    ((updateBody_phase s place.body).trans
    ((SeedPhase.segment place.status status_checked.1 status_checked.2 seedUpdateStatus_decode).trans
    (SeedPhase.segment place.tail tail_checked.1 tail_checked.2 seedUpdateTail_decode)))

theorem seedUpdateCall_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU) (place : SeedUpdateCallPlacement s) :
    ScopedSeedPhase scope s (seedUpdateReturned s) :=
  (ScopedSeedPhase.segment place.save save_checked.1 save_checked.2 seedUpdateSave_decode).trans
    ((seedUpdate_borrowed _ place.body).trans
    ((ScopedSeedPhase.segment place.status status_checked.1 status_checked.2 seedUpdateStatus_decode).trans
    (ScopedSeedPhase.segment place.tail tail_checked.1 tail_checked.2 seedUpdateTail_decode)))

end Crypto.SHA512Block.RISCV64
