import Models.KzgEvaluateImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.Kzg.Evaluate.X86_64

open Crypto.Kzg.Evaluate.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open X86
open Crypto.P256.PointMul.X86_64 (decodeChunk)

def instructions (adx : Bool) := if adx then x86ADXInstructions else x86Instructions
def domainDelta (adx : Bool) := if adx then x86ADXDomainDelta else x86DomainDelta
def subDelta (adx : Bool) := if adx then x86ADXSubDelta else x86SubDelta
def mulDelta (adx : Bool) := if adx then x86ADXMulDelta else x86MulDelta
def batchDelta (adx : Bool) := if adx then x86ADXBatchDelta else x86BatchDelta
def addDelta (adx : Bool) := if adx then x86ADXAddDelta else x86AddDelta
def powerDelta (adx : Bool) := if adx then x86ADXPowerDelta else x86PowerDelta
def countDelta (adx : Bool) := if adx then x86ADXCountDelta else x86CountDelta

def span (adx : Bool) (start count : Nat) : List Instr :=
  ((((instructions adx).drop start).take count).mapM decodeChunk).getD []

def decodeAt (adx : Bool) := instructionAt (decodeSequence decodeChunk Instr.len (byteLength (instructions adx)) 0 (instructions adx))

theorem layout (adx : Bool) :
    linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow
      0 (instructions adx) [(43, domainDelta adx), (284, subDelta adx), (325, batchDelta adx), (395, mulDelta adx), (422, mulDelta adx), (439, addDelta adx), (554, powerDelta adx), (571, subDelta adx), (588, mulDelta adx), (636, mulDelta adx)] 657 = true := by
  cases adx <;> decide +kernel

def setup := span false 0 14
def domainCall (adx : Bool) := span adx 14 1
def start := span false 15 2
def compare := span false 17 28
def hitCopy := span false 45 21
def hitExit := span false 66 1
def scanNext := span false 67 5
def rewind := span false 72 1
def subArgs := span false 73 5
def subCall (adx : Bool) := span adx 78 1
def next := span false 79 5
def batchArgs (adx : Bool) := span adx 84 3
def batchCall (adx : Bool) := span adx 87 1
def clear := span false 88 11
def scaleArgs := span false 99 5
def scaleCall (adx : Bool) := span adx 104 1
def weightArgs := span false 105 5
def weightCall (adx : Bool) := span adx 110 1
def addArgs := span false 111 3
def addCall (adx : Bool) := span adx 114 1
def copy := span false 115 8
def advance := span false 123 5
def exponent := span false 128 4
def powerArgs := span false 132 3
def powerCall (adx : Bool) := span adx 135 1
def minusArgs := span false 136 3
def minusCall (adx : Bool) := span adx 139 1
def factorArgs := span false 140 3
def factorCall (adx : Bool) := span adx 143 1
def reciprocal := span false 144 7
def finishArgs := span false 151 3
def finishCall (adx : Bool) := span adx 154 1
def leave := span false 155 9

theorem partition (adx : Bool) :
    span adx 0 164 =
      (setup ++ domainCall adx ++ start ++ compare ++ hitCopy ++
        hitExit ++ scanNext ++ rewind ++ subArgs ++ subCall adx ++
        next ++ batchArgs adx ++ batchCall adx ++ clear ++ scaleArgs ++
        scaleCall adx ++ weightArgs ++ weightCall adx ++ addArgs ++ addCall adx ++
        copy ++ advance ++ exponent ++ powerArgs ++ powerCall adx ++
        minusArgs ++ minusCall adx ++ factorArgs ++ factorCall adx ++ reciprocal ++
        finishArgs ++ finishCall adx ++ leave) ∧
    x86Calls = [43, 284, 325, 395, 422, 439, 554, 571, 588, 636] := by cases adx <;> decide +kernel

end Crypto.Kzg.Evaluate.X86_64
