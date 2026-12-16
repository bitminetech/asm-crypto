import Models.BlsG2MulProfileImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG2Mul.NativeLayout
open Crypto.Poly1305 (linkedLayout)
open Crypto.BlsG2MulProfileImage

theorem x86_layout :
    linkedLayout Crypto.P256.PointMul.X86_64.decodeChunk X86.Instr.len Crypto.AES128CTR.X86_64.flow
      0 x86Instructions [(339, x86DoubleDelta), (740, x86AddDelta), (1080, x86AddDelta)] 1104 = true := by
  decide +kernel

theorem x86_adx_layout :
    linkedLayout Crypto.P256.PointMul.X86_64.decodeChunk X86.Instr.len Crypto.AES128CTR.X86_64.flow
      0 x86ADXInstructions [(339, x86ADXDoubleDelta), (740, x86ADXAddDelta), (1080, x86ADXAddDelta)] 1104 = true := by
  decide +kernel

theorem riscv_layout :
    linkedLayout Crypto.P256.PointMul.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.Op.width Crypto.X25519.Invert.RISCV64.flow
      0 riscvInstructions [(104, riscvDoubleDelta), (210, riscvAddDelta), (226, riscvAddDelta)] 288 = true := by
  decide +kernel

#print axioms x86_layout
#print axioms x86_adx_layout
#print axioms riscv_layout
end Crypto.BlsG2Mul.NativeLayout
