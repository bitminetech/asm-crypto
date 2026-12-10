import Models.BlsFpPowStandardImage
import Proofs.BlsFpPow.ARMCode

namespace Crypto.BlsFpPow.ARM64.Standard

open Crypto.BlsFpPow.Standard
open Crypto.Keccak256.ARM64 (decodeChunk)

theorem decoded : (Crypto.BlsFpPow.Standard.arm64Instructions.mapM decodeChunk).isSome = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem checked_layout :
    Crypto.Poly1305.linkedLayout decodeChunk (fun _ => 4) Crypto.BlsFpPow.ARM64.flow
      (-Crypto.BlsFpPow.Standard.arm64MulDelta).toNat Crypto.BlsFpPow.Standard.arm64Instructions (Crypto.BlsFpPow.Standard.arm64CallSites.map (fun site => (site, 0))) 500 = true := by
  decide +kernel

end Crypto.BlsFpPow.ARM64.Standard
