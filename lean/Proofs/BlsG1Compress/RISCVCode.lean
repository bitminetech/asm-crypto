import Models.BlsG1CompressImage
import Proofs.ModularAdd.RISCVSail
import Proofs.RISCV64.Generated.SailBlsG1CompressDecode

namespace Crypto.BlsG1Compress.RISCV64

open LeanRV64D
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

def code : List Op := riscvInstructions.filterMap decodeChunk

theorem exact_code : riscvInstructions.mapM decodeChunk = some code := by decide +kernel

theorem wrapper_sail : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply blsg1compressDecodeAtStarts machine profile offset
  rw [← Option.some.inj blsg1compressDecodeStartsComplete]
  exact List.mem_range.mpr fits

end Crypto.BlsG1Compress.RISCV64
