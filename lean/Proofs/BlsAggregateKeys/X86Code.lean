import Models.BlsAggregateKeysImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.BlsAggregateKeys.X86_64

open Crypto.BlsAggregateKeys.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open X86
open Crypto.P256.PointMul.X86_64 (decodeChunk)

theorem same_wrapper : x86ADXInstructions = x86Instructions ∧
    x86ADXValidateDelta = x86ValidateDelta ∧ x86ADXAddDelta = x86AddDelta ∧
    x86ADXOneDelta = x86OneDelta := by decide +kernel

def span (start count : Nat) : List Instr :=
  (((x86Instructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk Instr.len (byteLength x86Instructions) 0 x86Instructions)

theorem layout :
    linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow
      0 x86Instructions [(218, x86ValidateDelta), (252, x86AddDelta)] 568 = true := by
  decide +kernel

def capture := span 0 13
def setup := span 13 43
def validateArgs := span 56 2
def validateCall := span 58 1
def gate := span 59 2
def addArgs := span 61 3
def addCall := span 64 1
def copyNext := span 65 5
def iterate := span 70 3
def commit := span 73 75
def restore := span 148 8
def emptyList := span 156 2

theorem partition :
    span 0 158 =
      (capture ++ setup ++ validateArgs ++ validateCall ++ gate ++ addArgs ++
        addCall ++ copyNext ++ iterate ++ commit ++ restore ++ emptyList) ∧
    x86Calls = [218, 252] := by decide +kernel

end Crypto.BlsAggregateKeys.X86_64
