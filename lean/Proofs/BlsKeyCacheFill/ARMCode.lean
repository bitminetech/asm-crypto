import Models.BlsKeyCacheFillImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.BlsKeyCacheFill.ARM64

open Crypto.BlsKeyCacheFill.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open Arm64 (State Instr)
open Crypto.Keccak256.ARM64 (decodeChunk)

def span (start count : Nat) : List Instr :=
  (((arm64Instructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk (fun _ => 4) (byteLength arm64Instructions) 0 arm64Instructions)

theorem layout :
    linkedLayout decodeChunk (fun _ => 4) Crypto.Poly1305.ARM64.flow
      0 arm64Instructions [(212, arm64ValidateDelta)] 360 = true := by
  decide +kernel

def capture := span 0 15
def compareCount := span 15 2
def clipEnd := span 17 1
def checkEnd := span 18 2
def locate := span 20 8
def compareKey := span 28 23
def validateArgs := span 51 2
def validateCall := span 53 1
def branch := span 54 2
def copyPoint := span 56 15
def storeEntry := span 71 9
def iterate := span 80 2
def restore := span 82 9

theorem partition :
    span 0 91 =
      (capture ++ compareCount ++ clipEnd ++ checkEnd ++ locate ++ compareKey ++
        validateArgs ++ validateCall ++ branch ++ copyPoint ++ storeEntry ++
        iterate ++ restore) ∧
    arm64Calls = [212] := by decide +kernel

end Crypto.BlsKeyCacheFill.ARM64
