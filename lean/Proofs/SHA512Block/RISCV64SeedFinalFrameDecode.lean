import Proofs.SHA512Block.RISCV64SeedSailPhases
import Proofs.SHA512Block.SailSHA512SeedFinalFrameDecode
import Proofs.SHA512Block.SailSHA512SeedFinalStatusDecode
import Proofs.SHA512Block.SailSHA512SeedFinalReturnDecode

namespace Crypto.SHA512Block.RISCV64

open Crypto.Poly1305.RISCV64
open Crypto.RISCV64.SailPort

theorem seedFinalize_frame_checked :
    checkFragment seedFinalizeFrameImage 0 (callerEnter 0) = true ∧
      (seedFinalizeFrameImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem seedFinalizeFrame_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < seedFinalizeFrameImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk seedFinalizeFrameImage m n := by
  apply sha512seedfinalframeDecodeAtStarts m profile
  have indexes : List.range seedFinalizeFrameImage.length = checkedSHA512SeedFinalFrameStarts :=
    Option.some.inj sha512seedfinalframeDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

theorem seedFinalize_status_checked :
    checkFragment seedFinalizeStatusImage 0 seedFinalizeStatus = true ∧
      (seedFinalizeStatusImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem seedFinalizeStatus_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < seedFinalizeStatusImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk seedFinalizeStatusImage m n := by
  apply sha512seedfinalstatusDecodeAtStarts m profile
  have indexes : List.range seedFinalizeStatusImage.length = checkedSHA512SeedFinalStatusStarts :=
    Option.some.inj sha512seedfinalstatusDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

theorem seedFinalize_leave_checked :
    checkFragment seedFinalizeReturnImage 0 (callerLeave 0) = true ∧
      (seedFinalizeReturnImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem seedFinalizeLeave_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < seedFinalizeReturnImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk seedFinalizeReturnImage m n := by
  apply sha512seedfinalreturnDecodeAtStarts m profile
  have indexes : List.range seedFinalizeReturnImage.length = checkedSHA512SeedFinalReturnStarts :=
    Option.some.inj sha512seedfinalreturnDecodeStartsComplete
  rw [← indexes]
  exact List.mem_range.mpr bound

end Crypto.SHA512Block.RISCV64
