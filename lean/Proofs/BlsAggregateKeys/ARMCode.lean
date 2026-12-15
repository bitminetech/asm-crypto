import Models.BlsAggregateKeysImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.BlsAggregateKeys.ARM64

open Crypto.BlsAggregateKeys.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open Arm64 (State Instr)
open Crypto.Keccak256.ARM64 (decodeChunk)

def span (start count : Nat) : List Instr :=
  (((arm64Instructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk (fun _ => 4) (byteLength arm64Instructions) 0 arm64Instructions)

theorem layout :
    linkedLayout decodeChunk (fun _ => 4) Crypto.Poly1305.ARM64.flow
      0 arm64Instructions [(148, arm64ValidateDelta), (168, arm64AddDelta)] 324 = true := by
  decide +kernel

def capture := span 0 12
def setup := span 12 23
def validateArgs := span 35 2
def validateCall := span 37 1
def gate := span 38 1
def addArgs := span 39 3
def addCall := span 42 1
def copyNext := span 43 7
def iterate := span 50 3
def commit := span 53 21
def restore := span 74 8
def emptyList := span 82 2

theorem partition :
    span 0 84 =
      (capture ++ setup ++ validateArgs ++ validateCall ++ gate ++ addArgs ++
        addCall ++ copyNext ++ iterate ++ commit ++ restore ++ emptyList) ∧
    arm64Calls = [148, 168] := by decide +kernel

end Crypto.BlsAggregateKeys.ARM64
