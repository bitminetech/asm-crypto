import Models.BlsClearCofactorImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

namespace Crypto.BlsClearCofactor.NativeLayout
open Crypto.Poly1305 (linkedLayout)
open Crypto.BlsClearCofactorImage

theorem x86_layout :
    linkedLayout Crypto.P256.PointMul.X86_64.decodeChunk X86.Instr.len Crypto.AES128CTR.X86_64.flow
      0 x86Instructions [(34, x86SignedDelta), (51, x86PsiDelta), (68, x86DoubleDelta), (81, x86Psi2Delta), (102, x86NegDelta), (131, x86AddDelta), (156, x86AddDelta), (181, x86SignedDelta), (210, x86AddDelta), (234, x86AddDelta), (251, x86NegDelta), (275, x86AddDelta)] 296 = true := by
  decide +kernel

theorem x86_adx_layout :
    linkedLayout Crypto.P256.PointMul.X86_64.decodeChunk X86.Instr.len Crypto.AES128CTR.X86_64.flow
      0 x86ADXInstructions [(34, x86ADXSignedDelta), (51, x86ADXPsiDelta), (68, x86ADXDoubleDelta), (81, x86ADXPsi2Delta), (102, x86ADXNegDelta), (131, x86ADXAddDelta), (156, x86ADXAddDelta), (181, x86ADXSignedDelta), (210, x86ADXAddDelta), (234, x86ADXAddDelta), (251, x86ADXNegDelta), (275, x86ADXAddDelta)] 296 = true := by
  decide +kernel

theorem riscv_layout :
    linkedLayout Crypto.P256.PointMul.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.Op.width Crypto.X25519.Invert.RISCV64.flow
      0 riscvInstructions [(40, riscvSignedDelta), (50, riscvPsiDelta), (60, riscvDoubleDelta), (70, riscvPsi2Delta), (82, riscvNegDelta), (98, riscvAddDelta), (112, riscvAddDelta), (126, riscvSignedDelta), (142, riscvAddDelta), (156, riscvAddDelta), (166, riscvNegDelta), (180, riscvAddDelta)] 214 = true := by
  decide +kernel

#print axioms x86_layout
#print axioms x86_adx_layout
#print axioms riscv_layout
end Crypto.BlsClearCofactor.NativeLayout
