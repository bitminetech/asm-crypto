import Models.BlsG2MulNegXImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG2MulNegX.NativeLayout
open Crypto.Poly1305 (linkedLayout)
open Crypto.BlsG2MulNegXImage

theorem x86_layout :
    linkedLayout Crypto.P256.PointMul.X86_64.decodeChunk X86.Instr.len Crypto.AES128CTR.X86_64.flow
      0 x86Instructions [(30, x86MulDelta), (41, x86NegDelta)] 60 = true := by
  decide +kernel

theorem x86_adx_layout :
    linkedLayout Crypto.P256.PointMul.X86_64.decodeChunk X86.Instr.len Crypto.AES128CTR.X86_64.flow
      0 x86ADXInstructions [(30, x86ADXMulDelta), (41, x86ADXNegDelta)] 60 = true := by
  decide +kernel

theorem riscv_layout :
    linkedLayout Crypto.P256.PointMul.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.Op.width Crypto.X25519.Invert.RISCV64.flow
      0 riscvInstructions [(40, riscvMulDelta), (48, riscvNegDelta)] 78 = true := by
  decide +kernel

#print axioms x86_layout
#print axioms x86_adx_layout
#print axioms riscv_layout
end Crypto.BlsG2MulNegX.NativeLayout
