import Proofs.BlsG1Uncompress.X86StandardArguments
import Proofs.BlsFpFromBytes.X86StandardInvocation
import Proofs.BlsFpFromBytes.X86ADXStandardInvocation
import Models.BlsG1UncompressADXImage
import Proofs.BlsFpSqrt.X86StandardInvocation

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.X86_64
open X86

def standardParseAt (base : Val) := base + BitVec.ofInt 64 x86FromBytesDelta
def standardMultiplyAt (base : Val) := base + BitVec.ofInt 64 x86MulDelta
def standardSqrtAt (base : Val) := base + BitVec.ofInt 64 x86SqrtDelta

/-- The nested parser multiplication is the same linked routine as the wrapper multiplication. -/
theorem standard_parser_multiply_image (base : Val) :
    Crypto.BlsFpFromBytes.StandardX86_64.multiplyBase (standardParseAt base) = standardMultiplyAt base := by
  simp only [Crypto.BlsFpFromBytes.StandardX86_64.multiplyBase, standardParseAt, standardMultiplyAt,
    x86FromBytesDelta, x86MulDelta, Crypto.BlsFpFromBytes.Standard.x86MulDelta, BitVec.add_assoc]
  bv_omega

/-- The accelerated linked wrapper has the same argument instructions at the
    checked instruction indices; its call displacements are checked separately. -/
def adxCode : List Instr := Crypto.BlsG1Uncompress.ADX.x86Instructions.filterMap decodeChunk

theorem adx_parser_args_code : (adxCode.drop 98).take 2 = standardParserArgs := by decide +kernel
theorem adx_square_args_code : (adxCode.drop 103).take 3 = standardSquareArgs := by decide +kernel
theorem adx_cube_args_code : (adxCode.drop 107).take 3 = standardCubeArgs := by decide +kernel
theorem adx_add_args_code : (adxCode.drop 111).take 3 = standardAddArgs := by decide +kernel
theorem adx_sqrt_args_code : (adxCode.drop 115).take 2 = standardSqrtArgs := by decide +kernel
theorem adx_sign_args_code : (adxCode.drop 120).take 2 = standardSignArgs := by decide +kernel

theorem standard_sqrt_multiply_image (base : Val) :
    Crypto.BlsFpSqrt.X86_64.Standard.multiplyAt false (standardSqrtAt base) = standardMultiplyAt base := by
  simp (config := {decide := true}) only [Crypto.BlsFpSqrt.X86_64.Standard.multiplyAt, Crypto.BlsFpSqrt.X86_64.Standard.calleeBase,
    Crypto.BlsFpSqrt.X86_64.Standard.targetDelta, standardSqrtAt, standardMultiplyAt,
    x86SqrtDelta, x86MulDelta, Crypto.BlsFpSqrt.Standard.x86MulDelta, BitVec.add_assoc, Bool.false_eq_true, ↓reduceIte]
  bv_omega

theorem adx_parser_multiply_image (base : Val) :
    Crypto.BlsFpFromBytes.StandardADXX86_64.multiplyBase (base + BitVec.ofInt 64 Crypto.BlsG1Uncompress.ADX.x86FromBytesDelta) =
      base + BitVec.ofInt 64 Crypto.BlsG1Uncompress.ADX.x86MulDelta := by
  simp only [Crypto.BlsFpFromBytes.StandardADXX86_64.multiplyBase, Crypto.BlsG1Uncompress.ADX.x86FromBytesDelta,
    Crypto.BlsG1Uncompress.ADX.x86MulDelta, Crypto.BlsFpFromBytes.StandardAccelerated.x86MulDelta, BitVec.add_assoc]
  bv_omega

theorem adx_sqrt_multiply_image (base : Val) :
    Crypto.BlsFpSqrt.X86_64.Standard.multiplyAt true (base + BitVec.ofInt 64 Crypto.BlsG1Uncompress.ADX.x86SqrtDelta) =
      base + BitVec.ofInt 64 Crypto.BlsG1Uncompress.ADX.x86MulDelta := by
  simp (config := {decide := true}) only [Crypto.BlsFpSqrt.X86_64.Standard.multiplyAt, Crypto.BlsFpSqrt.X86_64.Standard.calleeBase,
    Crypto.BlsFpSqrt.X86_64.Standard.targetDelta, Crypto.BlsG1Uncompress.ADX.x86SqrtDelta,
    Crypto.BlsG1Uncompress.ADX.x86MulDelta, Crypto.BlsFpSqrt.Standard.x86ADXMulDelta, BitVec.add_assoc, ↓reduceIte]
  bv_omega

end Crypto.BlsG1Uncompress.X86_64
