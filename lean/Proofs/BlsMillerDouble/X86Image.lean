import Models.BlsMillerDoubleImage
import Proofs.P256PointMul.Code
import Proofs.BlsG1Uncompress.X86Code
import Proofs.BlsG2Double.X86Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000

namespace Crypto.BlsMillerDouble.X86_64

open Crypto.BlsMillerDouble.Image
open Crypto.Poly1305 (linkedLayout)

open X86

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  (Crypto.BlsG1Uncompress.X86_64.decodeChunk bytes).orElse fun _ =>
    Crypto.BlsG2Double.X86_64.decodeChunk bytes

def calls : List (Nat × Int) :=
  [ (37, x86SquareDelta), (53, x86SquareDelta), (69, x86SquareDelta),
    (89, x86AddDelta), (112, x86AddDelta), (135, x86MulDelta),
    (161, x86AddDelta), (183, x86SubDelta), (206, x86MulDelta),
    (229, x86ScaleDelta), (245, x86NegDelta), (265, x86AddDelta),
    (291, x86MulDelta), (314, x86MulDelta), (338, x86ScaleDelta),
    (459, x86SquareDelta), (482, x86AddDelta), (501, x86SquareDelta),
    (521, x86SubDelta), (544, x86SubDelta), (570, x86AddDelta),
    (586, x86SquareDelta), (612, x86AddDelta), (632, x86SubDelta),
    (655, x86SubDelta), (678, x86MulDelta), (704, x86AddDelta),
    (730, x86AddDelta), (756, x86AddDelta), (776, x86SubDelta) ]

theorem exact_calls : calls.map Prod.fst = x86Calls := by decide +kernel

theorem layout :
    linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow
      0 x86Instructions calls 982 = true := by
  decide +kernel

def adx_calls : List (Nat × Int) :=
  [ (37, x86ADXSquareDelta), (53, x86ADXSquareDelta), (69, x86ADXSquareDelta),
    (89, x86ADXAddDelta), (112, x86ADXAddDelta), (135, x86ADXMulDelta),
    (161, x86ADXAddDelta), (183, x86ADXSubDelta), (206, x86ADXMulDelta),
    (229, x86ADXScaleDelta), (245, x86ADXNegDelta), (265, x86ADXAddDelta),
    (291, x86ADXMulDelta), (314, x86ADXMulDelta), (338, x86ADXScaleDelta),
    (459, x86ADXSquareDelta), (482, x86ADXAddDelta), (501, x86ADXSquareDelta),
    (521, x86ADXSubDelta), (544, x86ADXSubDelta), (570, x86ADXAddDelta),
    (586, x86ADXSquareDelta), (612, x86ADXAddDelta), (632, x86ADXSubDelta),
    (655, x86ADXSubDelta), (678, x86ADXMulDelta), (704, x86ADXAddDelta),
    (730, x86ADXAddDelta), (756, x86ADXAddDelta), (776, x86ADXSubDelta) ]

theorem adx_exact_calls : adx_calls.map Prod.fst = x86ADXCalls := by decide +kernel

theorem adx_layout :
    linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow
      0 x86ADXInstructions adx_calls 982 = true := by
  decide +kernel

#print axioms exact_calls
#print axioms layout
#print axioms adx_exact_calls
#print axioms adx_layout

end Crypto.BlsMillerDouble.X86_64
