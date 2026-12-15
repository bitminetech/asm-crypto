import Models.BlsKeyCacheFillImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.BlsKeyCacheFill.X86_64

open Crypto.BlsKeyCacheFill.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open X86
open Crypto.P256.PointMul.X86_64 (decodeChunk)

theorem same_wrapper : x86ADXInstructions = x86Instructions ∧
    x86ADXValidateDelta = x86ValidateDelta := by
  decide +kernel

def span (start count : Nat) : List Instr :=
  (((x86Instructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk Instr.len (byteLength x86Instructions) 0 x86Instructions)

theorem layout :
    linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow
      0 x86Instructions [(172, x86ValidateDelta)] 499 = true := by
  decide +kernel

def capture := span 0 14
def compareCount := span 14 2
def clipEnd := span 16 1
def checkEnd := span 17 2
def locate := span 19 9
def compareKey := span 28 20
def validateArgs := span 48 2
def validateCall := span 50 1
def copyKey := span 51 29
def validEntry := span 80 52
def invalidEntry := span 132 1
def iterate := span 133 2
def restore := span 135 9

theorem partition :
    span 0 144 =
      (capture ++ compareCount ++ clipEnd ++ checkEnd ++ locate ++ compareKey ++
        validateArgs ++ validateCall ++ copyKey ++ validEntry ++ invalidEntry ++
        iterate ++ restore) ∧
    x86Calls = [172] := by decide +kernel

end Crypto.BlsKeyCacheFill.X86_64
