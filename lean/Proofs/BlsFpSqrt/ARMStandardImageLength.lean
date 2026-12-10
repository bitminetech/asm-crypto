import Proofs.BlsFpPow.ARMStandardABI
namespace Crypto.BlsFpSqrt.ARM64.Standard
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem product_length : (Crypto.BlsFpMul.ARM64.StandardPublic.program 0#64).code.length = 1824 := by decide +kernel
end Crypto.BlsFpSqrt.ARM64.Standard
