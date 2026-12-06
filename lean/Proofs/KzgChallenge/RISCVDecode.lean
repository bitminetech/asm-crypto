import Proofs.KzgChallenge.RISCVCode
import Proofs.RISCV64.Generated.SailKzgChallengeProbeDecode
import Proofs.RISCV64.Generated.SailKzgChallengeRunnerDecode
import Proofs.Poly1305.RISCV64SailSchedule

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.Poly1305.RISCV64 (decodeChunk)
open Crypto.RISCV64.SailPort
open LeanRV64D

def Image.chunks : Image → List (Array UInt8)
  | .linuxProbe => probeInstructions
  | .linuxRunner => runnerInstructions

theorem chunks_match (image : Image) :
    (image.chunks.foldl (· ++ ·) #[]) = image.linked.code.data := by
  cases image <;> decide +kernel

theorem wrapper_valid (image : Image) :
    (image.chunks.all fun chunk => (decodeChunk chunk).any validPoly) = true := by
  cases image <;> decide +kernel

theorem sail_certificate (image : Image) (machine : RegisterMachine) (idx : Nat)
    (profile : DecodeProfile machine) (within : idx < image.chunks.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk image.chunks machine idx := by
  cases image
  · apply kzgchallengeprobeDecodeAtStarts machine profile idx
    rw [← Option.some.inj kzgchallengeprobeDecodeStartsComplete]
    exact List.mem_range.mpr within
  · apply kzgchallengerunnerDecodeAtStarts machine profile idx
    rw [← Option.some.inj kzgchallengerunnerDecodeStartsComplete]
    exact List.mem_range.mpr within

end Crypto.Kzg.Challenge.RISCV64
