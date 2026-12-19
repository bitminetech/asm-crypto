import Models.BlsMillerLoopImage
import Proofs.P256PointMul.Code
import Proofs.BlsMillerDouble.X86Image
import Proofs.BlsFp12CyclotomicPow.X86Code

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 24000000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.BlsMillerLoop.Image
open Crypto.Poly1305 (linkedLayout)

open X86

def decodeChunk (bs : Array UInt8) : Option Instr :=
  (Crypto.BlsMillerDouble.X86_64.decodeChunk bs).orElse fun _ =>
    Crypto.BlsFp12CyclotomicPow.X86_64.decodeChunk bs

def calls : List (Nat × Int) :=
  [(1051, x86SquareDelta),
   (1103, x86DoubleDelta),
   (1122, x86MulLineDelta),
   (1211, x86AddDelta),
   (1230, x86MulLineDelta)]

theorem exact_calls : calls.map Prod.fst = x86Calls := by decide +kernel

theorem layout :
    linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow
      0 x86Instructions calls 1299 = true := by decide +kernel

def adx_calls : List (Nat × Int) :=
  [(1051, x86ADXSquareDelta),
   (1103, x86ADXDoubleDelta),
   (1122, x86ADXMulLineDelta),
   (1211, x86ADXAddDelta),
   (1230, x86ADXMulLineDelta)]

theorem adx_exact_calls : adx_calls.map Prod.fst = x86ADXCalls := by decide +kernel

theorem adx_layout :
    linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow
      0 x86ADXInstructions adx_calls 1299 = true := by decide +kernel

#print axioms exact_calls
#print axioms layout
#print axioms adx_exact_calls
#print axioms adx_layout

end Crypto.BlsMillerLoop.X86_64
