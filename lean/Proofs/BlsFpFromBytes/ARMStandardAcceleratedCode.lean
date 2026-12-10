import Proofs.BlsFpFromBytes.ARMStandardCode
import Models.BlsFpFromBytesStandardAcceleratedImage

namespace Crypto.BlsFpFromBytes.StandardARM64

/-- The accelerated ARM parser has the same instruction image as the baseline parser. -/
theorem accelerated_image :
    StandardAccelerated.arm64Instructions = Standard.arm64Instructions := by
  decide +kernel

end Crypto.BlsFpFromBytes.StandardARM64
