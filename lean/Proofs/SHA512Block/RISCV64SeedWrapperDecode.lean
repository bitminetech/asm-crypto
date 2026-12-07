import Proofs.SHA512Block.RISCV64SeedSailPhases
import Proofs.SHA512Block.SailSHA512SeedWrapperSaveDecode
import Proofs.SHA512Block.SailSHA512SeedWrapperInitDecode
import Proofs.SHA512Block.SailSHA512SeedWrapperUpdateDecode
import Proofs.SHA512Block.SailSHA512SeedWrapperFinalDecode
import Proofs.SHA512Block.SailSHA512SeedWrapperStatusDecode
import Proofs.SHA512Block.SailSHA512SeedWrapperReturnDecode

namespace Crypto.SHA512Block.RISCV64

open Crypto.Poly1305.RISCV64
open Crypto.RISCV64.SailPort

theorem seedWrapper_save_checked :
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

theorem seedWrapper_initArgs_checked :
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

theorem seedWrapper_updateArgs_checked :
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

theorem seedWrapper_finalArgs_checked :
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

theorem seedWrapper_status_checked :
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

theorem seedWrapper_leave_checked :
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

end Crypto.SHA512Block.RISCV64
