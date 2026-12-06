import Proofs.SHA512Block.RISCV64BorrowedSHA
import Proofs.SHA512Block.RISCV64SeedFinalizeResult
import Proofs.SHA512Block.SailSHA512SeedFinalFrameDecode
import Proofs.SHA512Block.SailSHA512SeedFinalStatusDecode
import Proofs.SHA512Block.SailSHA512SeedFinalReturnDecode

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64
open Crypto.RISCV64.SailPort

def seedFinalizeBeforeReturn (s : CPU) :=
  execute seedFinalizeStatus (seedFinalBody (seedFinalizeEntered s))

def seedFinalizeReturned (s : CPU) :=
  execute (callerLeave 0) (seedFinalizeBeforeReturn s)

structure SeedFinalizeCallPlacement (s : CPU) where
  enter : Part seedFinalizeFrameImage (callerEnter 0) s
  body : SeedFinalizePlacement (seedFinalizeEntered s)
  status : Part seedFinalizeStatusImage seedFinalizeStatus (seedFinalBody (seedFinalizeEntered s))
  leave : Part seedFinalizeReturnImage (callerLeave 0) (seedFinalizeBeforeReturn s)

private theorem frame_checked :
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

private theorem status_checked :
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

private theorem leave_checked :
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem seedFinalizeCall_sail (s : CPU) (seed : Vector UInt8 32)
    (inv : SeedFinalizeInput (seedFinalizeEntered s) seed)
    (place : SeedFinalizeCallPlacement s) :
    SeedPhase s (seedFinalizeReturned s) :=
  (SeedPhase.segment place.enter frame_checked.1 frame_checked.2 seedFinalizeFrame_decode).trans
    ((seedFinalBody_sail _ seed (seedCompressor_ready _ seed inv) place.body).trans
    ((SeedPhase.segment place.status status_checked.1 status_checked.2 seedFinalizeStatus_decode).trans
    (SeedPhase.segment place.leave leave_checked.1 leave_checked.2 seedFinalizeLeave_decode)))

set_option maxRecDepth 8192 in
theorem seedFinalizeCall_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU) (seed : Vector UInt8 32)
    (inv : SeedFinalizeInput (seedFinalizeEntered s) seed)
    (place : SeedFinalizeCallPlacement s) :
    ScopedSeedPhase scope s (seedFinalizeReturned s) :=
  (ScopedSeedPhase.segment place.enter frame_checked.1 frame_checked.2 seedFinalizeFrame_decode).trans
    ((seedFinalBody_borrowed _ seed (seedCompressor_ready _ seed inv) place.body).trans
    ((ScopedSeedPhase.segment place.status status_checked.1 status_checked.2 seedFinalizeStatus_decode).trans
    (ScopedSeedPhase.segment place.leave leave_checked.1 leave_checked.2 seedFinalizeLeave_decode)))

end Crypto.SHA512Block.RISCV64
