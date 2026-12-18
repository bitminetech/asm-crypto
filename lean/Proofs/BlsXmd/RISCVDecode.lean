import Proofs.BlsXmd.RISCVCode
import Proofs.RISCV64.Generated.SailBlsXmdOuterDecode
import Proofs.RISCV64.Generated.SailBlsXmdProbeDecode
import Proofs.RISCV64.Generated.SailBlsXmdRunnerDecode
import Proofs.Poly1305.RISCV64SailSchedule

namespace Crypto.BlsXmd.RISCV64

open Crypto.Poly1305.RISCV64 (decodeChunk)
open Crypto.RISCV64.SailPort
open LeanRV64D

def Image.chunks : Image → List (Array UInt8)
  | .linuxProbe => probeInstructions
  | .linuxRunner => runnerInstructions

set_option maxHeartbeats 6000000
theorem chunks_match (image : Image) :
    (image.chunks.foldl (· ++ ·) #[]) = image.artifact.instructions := by
  cases image <;> decide +kernel

theorem wrapper_valid (image : Image) :
    (image.chunks.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  cases image <;> decide +kernel

theorem sail_certificate (image : Image) (machine : RegisterMachine) (idx : Nat)
    (profile : DecodeProfile machine) (within : idx < image.chunks.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk image.chunks machine idx := by
  cases image
  · apply blsxmdprobeDecodeAtStarts machine profile idx
    rw [← Option.some.inj blsxmdprobeDecodeStartsComplete]
    exact List.mem_range.mpr within
  · apply blsxmdrunnerDecodeAtStarts machine profile idx
    rw [← Option.some.inj blsxmdrunnerDecodeStartsComplete]
    exact List.mem_range.mpr within

theorem outer_chunks :
    outerInstructions.foldl (· ++ ·) #[] = outer.image := by decide +kernel

theorem outer_valid :
    (outerInstructions.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

theorem outer_certificate (machine : RegisterMachine) (idx : Nat)
    (profile : DecodeProfile machine) (within : idx < outerInstructions.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk outerInstructions machine idx := by
  apply blsxmdouterDecodeAtStarts machine profile idx
  rw [← Option.some.inj blsxmdouterDecodeStartsComplete]
  exact List.mem_range.mpr within

#print axioms chunks_match
#print axioms wrapper_valid
#print axioms sail_certificate
#print axioms outer_chunks
#print axioms outer_valid
#print axioms outer_certificate

end Crypto.BlsXmd.RISCV64
