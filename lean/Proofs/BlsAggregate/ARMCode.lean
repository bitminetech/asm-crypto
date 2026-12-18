import Models.BlsAggregateImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.BlsAggregate.ARM64

open Crypto.BlsAggregate.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open Arm64 (State Instr)
open Crypto.Keccak256.ARM64 (decodeChunk)

def span (start count : Nat) : List Instr :=
  (((arm64Instructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk (fun _ => 4) (byteLength arm64Instructions) 0 arm64Instructions)

theorem layout :
    linkedLayout decodeChunk (fun _ => 4) Crypto.Poly1305.ARM64.flow
      0 arm64Instructions [(196, arm64UncompressDelta), (216, arm64AddDelta),
        (252, arm64CompressDelta)] 304 = true := by
  decide +kernel

def capture := span 0 12
def setup := span 12 35
def parseArgs := span 47 2
def parseCall := span 49 1
def gate := span 50 1
def addArgs := span 51 3
def addCall := span 54 1
def exchange := span 55 3
def iterate := span 58 3
def compressArgs := span 61 2
def compressCall := span 63 1
def success := span 64 2
def emptyList := span 66 2
def invalidSignature := span 68 1
def restore := span 69 8

theorem partition :
    span 0 77 =
      (capture ++ setup ++ parseArgs ++ parseCall ++ gate ++ addArgs ++ addCall ++
        exchange ++ iterate ++ compressArgs ++ compressCall ++ success ++ emptyList ++
        invalidSignature ++ restore) ∧ arm64Calls = [196, 216, 252] := by decide +kernel

#print axioms layout
#print axioms partition

end Crypto.BlsAggregate.ARM64
