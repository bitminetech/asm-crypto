import Models.KzgBatchInverseImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.Kzg.BatchInverse.X86_64

open Crypto.Kzg.BatchInverse.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open X86
open Crypto.P256.PointMul.X86_64 (decodeChunk)

def instructions (adx : Bool) := if adx then x86ADXInstructions else x86Instructions
def mulDelta (adx : Bool) := if adx then x86ADXMulDelta else x86MulDelta
def inverseDelta (adx : Bool) := if adx then x86ADXInverseDelta else x86InverseDelta
def oneDelta (adx : Bool) := if adx then x86ADXOneDelta else x86OneDelta

def span (adx : Bool) (start count : Nat) : List Instr :=
  ((((instructions adx).drop start).take count).mapM decodeChunk).getD []

def decodeAt (adx : Bool) := instructionAt (decodeSequence decodeChunk Instr.len (byteLength (instructions adx)) 0 (instructions adx))

theorem layout (adx : Bool) :
    linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow
      0 (instructions adx) [(153, mulDelta adx), (215, inverseDelta adx), (295, mulDelta adx), (346, mulDelta adx)] 411 = true := by
  cases adx <;> decide +kernel

def init (adx : Bool) := span adx 0 21
def gate := span false 21 2
def forwardBody := span false 23 17
def forwardArgs := span false 40 3
def forwardCall (adx : Bool) := span adx 43 1
def saveProduct := span false 44 8
def forwardStep := span false 52 2
def inverseArgs := span false 54 2
def inverseCall (adx : Bool) := span adx 56 1
def backGate := span false 57 2
def lookup := span false 59 10
def skipZero := span false 69 6
def outputArgs := span false 75 3
def outputCall (adx : Bool) := span adx 78 1
def saveOutput := span false 79 8
def suffixArgs := span false 87 3
def suffixCall (adx : Bool) := span adx 90 1
def backStep := span false 91 9
def restore := span false 100 9

theorem partition (adx : Bool) :
    span adx 0 109 =
      (init adx ++ gate ++ forwardBody ++ forwardArgs ++ forwardCall adx ++
        saveProduct ++ forwardStep ++ inverseArgs ++ inverseCall adx ++ backGate ++
        lookup ++ skipZero ++ outputArgs ++ outputCall adx ++ saveOutput ++
        suffixArgs ++ suffixCall adx ++ backStep ++ restore) ∧
    x86Calls = [153, 215, 295, 346] := by cases adx <;> decide +kernel

end Crypto.Kzg.BatchInverse.X86_64
