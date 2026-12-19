import Models.KzgTrustedSetupOfBytesImage
import Proofs.ModularAdd.RISCVSail
import Proofs.RISCV64.Generated.SailKzgTrustedSetupOfBytesDecode

namespace Crypto.Kzg.TrustedSetupOfBytes.RISCV64

open Crypto.KzgTrustedSetupOfBytes.Image

open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)
open Crypto.RISCV64.SailPort

def code : List Op := riscvInstructions.filterMap decodeChunk

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 15000 in
theorem exact_code : riscvInstructions.mapM decodeChunk = some code := by decide +kernel

set_option maxRecDepth 16000 in
theorem wrapper_sail : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply kzgtrustedsetupofbytesDecodeAtStarts machine profile
  rw [← Option.some.inj kzgtrustedsetupofbytesDecodeStartsComplete]
  exact List.mem_range.mpr fits

#print axioms exact_code
#print axioms wrapper_sail
end Crypto.Kzg.TrustedSetupOfBytes.RISCV64
