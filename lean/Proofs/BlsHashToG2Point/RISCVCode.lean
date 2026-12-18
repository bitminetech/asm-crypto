import Models.BlsHashToG2PointImage
import Proofs.ModularAdd.RISCVSail
import Proofs.RISCV64.Generated.SailBlsHashToG2PointDecode

namespace Crypto.BlsHashToG2Point.RISCV64

open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)
open Crypto.RISCV64.SailPort

def code : List Op := riscvInstructions.filterMap decodeChunk

set_option maxRecDepth 15000 in
theorem exact_code : riscvInstructions.mapM decodeChunk = some code := by decide +kernel

set_option maxRecDepth 16000 in
theorem wrapper_sail : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply blshashtog2pointDecodeAtStarts machine profile
  rw [← Option.some.inj blshashtog2pointDecodeStartsComplete]
  exact List.mem_range.mpr fits

#print axioms exact_code
#print axioms wrapper_sail
end Crypto.BlsHashToG2Point.RISCV64
