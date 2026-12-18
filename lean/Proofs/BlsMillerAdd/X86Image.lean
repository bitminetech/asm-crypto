import Models.BlsMillerAddImage
import Proofs.P256PointMul.Code
import Proofs.BlsG1Uncompress.X86Code
import Proofs.BlsG2Double.X86Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000

namespace Crypto.BlsMillerAdd.X86_64

open Crypto.BlsMillerAdd.Image
open Crypto.Poly1305 (linkedLayout)

open X86

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  (Crypto.BlsG1Uncompress.X86_64.decodeChunk bytes).orElse fun _ =>
    Crypto.BlsG2Double.X86_64.decodeChunk bytes

def calls : List (Nat × Int) :=
  [ (46, x86SquareDelta), (70, x86MulDelta), (92, x86MulDelta),
    (111, x86SubDelta), (134, x86MulDelta), (153, x86SubDelta),
    (175, x86MulDelta), (194, x86MulDelta), (218, x86MulDelta),
    (236, x86SubDelta), (256, x86ScaleDelta), (269, x86NegDelta),
    (292, x86ScaleDelta), (484, x86G2AddDelta) ]

theorem exact_calls : calls.map Prod.fst = x86Calls := by decide +kernel

theorem layout :
    linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow
      0 x86Instructions calls 508 = true := by
  decide +kernel

def adx_calls : List (Nat × Int) :=
  [ (46, x86ADXSquareDelta), (70, x86ADXMulDelta), (92, x86ADXMulDelta),
    (111, x86ADXSubDelta), (134, x86ADXMulDelta), (153, x86ADXSubDelta),
    (175, x86ADXMulDelta), (194, x86ADXMulDelta), (218, x86ADXMulDelta),
    (236, x86ADXSubDelta), (256, x86ADXScaleDelta), (269, x86ADXNegDelta),
    (292, x86ADXScaleDelta), (484, x86ADXG2AddDelta) ]

theorem adx_exact_calls : adx_calls.map Prod.fst = x86ADXCalls := by decide +kernel

theorem adx_layout :
    linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow
      0 x86ADXInstructions adx_calls 508 = true := by
  decide +kernel

#print axioms exact_calls
#print axioms layout
#print axioms adx_exact_calls
#print axioms adx_layout

end Crypto.BlsMillerAdd.X86_64
