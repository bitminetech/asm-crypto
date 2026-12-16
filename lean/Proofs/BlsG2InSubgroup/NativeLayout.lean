import Models.BlsG2InSubgroupImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG2InSubgroup.NativeLayout
open Crypto.Poly1305 (linkedLayout)
open Crypto.BlsG2InSubgroupImage

theorem x86_layout :
    linkedLayout Crypto.P256.PointMul.X86_64.decodeChunk X86.Instr.len Crypto.AES128CTR.X86_64.flow
      0 x86Instructions [(50, x86SignedDelta), (67, x86PsiDelta), (87, x86AddDelta)] 248 = true := by
  decide +kernel

theorem x86_adx_layout :
    linkedLayout Crypto.P256.PointMul.X86_64.decodeChunk X86.Instr.len Crypto.AES128CTR.X86_64.flow
      0 x86ADXInstructions [(50, x86ADXSignedDelta), (67, x86ADXPsiDelta), (87, x86ADXAddDelta)] 248 = true := by
  decide +kernel

theorem riscv_layout :
    linkedLayout Crypto.P256.PointMul.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.Op.width Crypto.X25519.Invert.RISCV64.flow
      0 riscvInstructions [(42, riscvSignedDelta), (54, riscvPsiDelta), (66, riscvAddDelta)] 202 = true := by
  decide +kernel

#print axioms x86_layout
#print axioms x86_adx_layout
#print axioms riscv_layout
end Crypto.BlsG2InSubgroup.NativeLayout
