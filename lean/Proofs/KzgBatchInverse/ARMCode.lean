import Models.KzgBatchInverseImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.Kzg.BatchInverse.ARM64

open Crypto.Kzg.BatchInverse.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open Arm64 (State Instr)
open Crypto.Keccak256.ARM64 (decodeChunk)

def span (start count : Nat) : List Instr :=
  (((arm64Instructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk (fun _ => 4) (byteLength arm64Instructions) 0 arm64Instructions)

theorem layout :
    linkedLayout decodeChunk (fun _ => 4) Crypto.Poly1305.ARM64.flow
      0 arm64Instructions [(160, arm64MulDelta), (196, arm64InverseDelta), (284, arm64MulDelta), (316, arm64MulDelta)] 372 = true := by
  decide +kernel

def init := span 0 19
def gate := span 19 2
def forwardBody := span 21 16
def forwardArgs := span 37 3
def forwardCall := span 40 1
def saveProduct := span 41 4
def forwardStep := span 45 2
def inverseArgs := span 47 2
def inverseCall := span 49 1
def backGate := span 50 1
def lookup := span 51 13
def skipZero := span 64 4
def outputArgs := span 68 3
def outputCall := span 71 1
def saveOutput := span 72 4
def suffixArgs := span 76 3
def suffixCall := span 79 1
def backStep := span 80 5
def restore := span 85 9

theorem partition :
    span 0 94 =
      (init ++ gate ++ forwardBody ++ forwardArgs ++ forwardCall ++
        saveProduct ++ forwardStep ++ inverseArgs ++ inverseCall ++ backGate ++
        lookup ++ skipZero ++ outputArgs ++ outputCall ++ saveOutput ++
        suffixArgs ++ suffixCall ++ backStep ++ restore) ∧
    arm64Calls = [160, 196, 284, 316] := by decide +kernel

end Crypto.Kzg.BatchInverse.ARM64
