import Models.KzgTrustedSetupOfBytesImage
import Proofs.Keccak256.ARM64Code

namespace Crypto.Kzg.TrustedSetupOfBytes.ARM64

open Crypto.KzgTrustedSetupOfBytes.Image

open Arm64
open Crypto.Keccak256.ARM64 (decodeChunk)

def code : List Instr := arm64Instructions.filterMap decodeChunk

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3200000 in
theorem exact_code : arm64Instructions.mapM decodeChunk = some code := by
  decide +kernel

#print axioms exact_code
end Crypto.Kzg.TrustedSetupOfBytes.ARM64
