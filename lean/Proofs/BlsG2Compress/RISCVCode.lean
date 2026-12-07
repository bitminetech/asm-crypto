import Models.BlsG2CompressImage
import Proofs.ModularAdd.RISCVSail
import Proofs.RISCV64.Generated.SailBlsG2CompressDecode

namespace Crypto.BlsG2Compress.RISCV64

open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)
open Crypto.RISCV64.SailPort

def code : List Op := riscvInstructions.filterMap decodeChunk

set_option maxRecDepth 15000 in
theorem exact_code : riscvInstructions.mapM decodeChunk = some code := by decide +kernel

theorem wrapper_sail : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply blsg2compressDecodeAtStarts machine profile
  rw [← Option.some.inj blsg2compressDecodeStartsComplete]
  exact List.mem_range.mpr fits

end Crypto.BlsG2Compress.RISCV64
