import Models.BlsG1MulProfileImage
import Models.BlsG1MulStandardImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG1Mul.NativeLayout
open Crypto.Poly1305 (linkedLayout)
open Crypto.BlsG1MulProfileImage

theorem arm_profile_binding :
    Crypto.BlsG1MulStandardImage.arm64Instructions = arm64Instructions ∧
    Crypto.BlsG1MulStandardImage.arm64DoubleDelta = arm64DoubleDelta ∧
    Crypto.BlsG1MulStandardImage.arm64AddDelta = arm64AddDelta := by
  decide +kernel

theorem x86_layout :
    linkedLayout Crypto.P256.PointMul.X86_64.decodeChunk X86.Instr.len Crypto.AES128CTR.X86_64.flow
      0 x86Instructions [(208, x86DoubleDelta), (478, x86AddDelta), (682, x86AddDelta)] 706 = true := by
  decide +kernel

theorem x86_adx_layout :
    linkedLayout Crypto.P256.PointMul.X86_64.decodeChunk X86.Instr.len Crypto.AES128CTR.X86_64.flow
      0 x86ADXInstructions [(208, x86ADXDoubleDelta), (478, x86ADXAddDelta), (682, x86ADXAddDelta)] 706 = true := by
  decide +kernel

theorem riscv_layout :
    linkedLayout Crypto.P256.PointMul.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.Op.width Crypto.X25519.Invert.RISCV64.flow
      0 riscvInstructions [(82, riscvDoubleDelta), (184, riscvAddDelta), (200, riscvAddDelta)] 242 = true := by
  decide +kernel

#print axioms arm_profile_binding
#print axioms x86_layout
#print axioms x86_adx_layout
#print axioms riscv_layout
end Crypto.BlsG1Mul.NativeLayout
