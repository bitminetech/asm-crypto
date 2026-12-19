import Models.KzgVerifyImplImage
import Proofs.P256PointMul.Code
import Proofs.BlsMillerLoop.X86Image

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 28000000

namespace Crypto.Kzg.VerifyImpl.X86_64

open Crypto.KzgVerifyImpl.Image
open Crypto.Poly1305 (linkedLayout)

open X86

abbrev decodeChunk := BlsMillerLoop.X86_64.decodeChunk

def calls : List (Nat × Int) :=
  [(44, x86NegDelta),
   (63, x86CanonicalDelta),
   (325, x86G1MulDelta),
   (345, x86G1AddDelta),
   (828, x86Fp2NegDelta),
   (1113, x86NegDelta),
   (1132, x86CanonicalDelta),
   (1622, x86G2MulDelta),
   (1644, x86G2AddDelta),
   (1670, x86PairingDelta)]

theorem exact_calls : calls.map Prod.fst = x86Calls := by decide +kernel

theorem layout :
    linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow
      0 x86Instructions calls 1689 = true := by decide +kernel

def adx_calls : List (Nat × Int) :=
  [(44, x86ADXNegDelta),
   (63, x86ADXCanonicalDelta),
   (325, x86ADXG1MulDelta),
   (345, x86ADXG1AddDelta),
   (828, x86ADXFp2NegDelta),
   (1113, x86ADXNegDelta),
   (1132, x86ADXCanonicalDelta),
   (1622, x86ADXG2MulDelta),
   (1644, x86ADXG2AddDelta),
   (1670, x86ADXPairingDelta)]

theorem adx_exact_calls : adx_calls.map Prod.fst = x86ADXCalls := by decide +kernel

theorem adx_layout :
    linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow
      0 x86ADXInstructions adx_calls 1689 = true := by decide +kernel

#print axioms exact_calls
#print axioms layout
#print axioms adx_exact_calls
#print axioms adx_layout

end Crypto.Kzg.VerifyImpl.X86_64
