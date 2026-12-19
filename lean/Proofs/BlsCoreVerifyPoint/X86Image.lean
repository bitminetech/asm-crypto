import Models.BlsCoreVerifyPointImage
import Proofs.P256PointMul.Code
import Proofs.BlsMillerLoop.X86Image

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 28000000

namespace Crypto.BlsCoreVerifyPoint.X86_64

open Crypto.BlsCoreVerifyPoint.Image
open Crypto.Poly1305 (linkedLayout)

open X86

abbrev decodeChunk := BlsMillerLoop.X86_64.decodeChunk

def calls : List (Nat × Int) :=
  [(46, x86UncompressDelta),
   (71, x86SubgroupDelta),
   (363, x86NegDelta),
   (392, x86HashDelta),
   (666, x86PairingDelta)]

theorem exact_calls : calls.map Prod.fst = x86Calls := by decide +kernel

theorem layout :
    linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow
      0 x86Instructions calls 685 = true := by decide +kernel

def adx_calls : List (Nat × Int) :=
  [(46, x86ADXUncompressDelta),
   (71, x86ADXSubgroupDelta),
   (363, x86ADXNegDelta),
   (392, x86ADXHashDelta),
   (666, x86ADXPairingDelta)]

theorem adx_exact_calls : adx_calls.map Prod.fst = x86ADXCalls := by decide +kernel

theorem adx_layout :
    linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow
      0 x86ADXInstructions adx_calls 685 = true := by decide +kernel

#print axioms exact_calls
#print axioms layout
#print axioms adx_exact_calls
#print axioms adx_layout

end Crypto.BlsCoreVerifyPoint.X86_64
