import Models.BlsSkToPkImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.BlsSkToPk.ARM64

open Crypto.BlsSkToPk.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open Arm64 (State Instr)
open Crypto.Keccak256.ARM64 (decodeChunk)

def span (start count : Nat) : List Instr :=
  (((arm64Instructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk (fun _ => 4) (byteLength arm64Instructions) 0 arm64Instructions)

theorem layout :
    linkedLayout decodeChunk (fun _ => 4) Crypto.Poly1305.ARM64.flow
      0 arm64Instructions [(48, arm64SecretDelta), (164, arm64MultiplyDelta), (176, arm64CompressDelta)] 212 = true := by
  decide +kernel

def capture := span 0 12
def secretCall := span 12 1
def gate := span 13 1
def generatorSetup := span 14 3
def generatorCopy := span 17 12
def oneSetup := span 29 3
def oneCopy := span 32 6
def mulArgs := span 38 3
def mulCall := span 41 1
def compressArgs := span 42 2
def compressCall := span 44 1
def success := span 45 1
def restore := span 46 8

theorem partition :
    arm64Instructions.mapM decodeChunk = some
      (capture ++ secretCall ++ gate ++ generatorSetup ++ generatorCopy ++ oneSetup ++ oneCopy ++
        mulArgs ++ mulCall ++ compressArgs ++ compressCall ++ success ++ restore) ∧
    arm64Calls = [48, 164, 176] := by decide +kernel

end Crypto.BlsSkToPk.ARM64
