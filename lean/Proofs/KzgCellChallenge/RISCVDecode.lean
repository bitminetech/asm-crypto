import Models.KzgCellChallengeImage
import Proofs.RISCV64.Generated.SailKzgCellChallengeProbeDecode
import Proofs.RISCV64.Generated.SailKzgCellChallengeRunnerDecode
import Proofs.Poly1305.RISCV64SailSchedule

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.Poly1305.RISCV64 (decodeChunk)
open Crypto.RISCV64.SailPort
open LeanRV64D

inductive Image where
  | linuxProbe | linuxRunner
  deriving DecidableEq

def Image.artifact : Image → Profiles.Linked
  | .linuxProbe => Profiles.linux_riscv64_probe
  | .linuxRunner => Profiles.linux_riscv64_runner

def Image.linked (image : Image) : LinkedImage := image.artifact.body

def Image.chunks : Image → List (Array UInt8)
  | .linuxProbe => probeInstructions
  | .linuxRunner => runnerInstructions

set_option maxHeartbeats 1800000 in
theorem chunks_match (image : Image) :
    (image.chunks.foldl (· ++ ·) #[]) = image.linked.code.data := by
  cases image <;> decide +kernel

theorem wrapper_valid (image : Image) :
    (image.chunks.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  cases image <;> decide +kernel

theorem sail_certificate (image : Image) (machine : RegisterMachine) (idx : Nat)
    (profile : DecodeProfile machine) (within : idx < image.chunks.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk image.chunks machine idx := by
  cases image
  · apply kzgcellchallengeprobeDecodeAtStarts machine profile idx
    rw [← Option.some.inj kzgcellchallengeprobeDecodeStartsComplete]
    exact List.mem_range.mpr within
  · apply kzgcellchallengerunnerDecodeAtStarts machine profile idx
    rw [← Option.some.inj kzgcellchallengerunnerDecodeStartsComplete]
    exact List.mem_range.mpr within

end Crypto.Kzg.CellChallenge.RISCV64
