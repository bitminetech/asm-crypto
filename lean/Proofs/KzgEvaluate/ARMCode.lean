import Models.KzgEvaluateImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.Kzg.Evaluate.ARM64

open Crypto.Kzg.Evaluate.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open Arm64 (State Instr)
open Crypto.Keccak256.ARM64 (decodeChunk)

def span (start count : Nat) : List Instr :=
  (((arm64Instructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk (fun _ => 4) (byteLength arm64Instructions) 0 arm64Instructions)

theorem layout :
    linkedLayout decodeChunk (fun _ => 4) Crypto.Poly1305.ARM64.flow
      0 arm64Instructions [(60, arm64DomainDelta), (200, arm64SubDelta), (228, arm64BatchDelta), (260, arm64MulDelta), (276, arm64MulDelta), (292, arm64AddDelta), (356, arm64PowerDelta), (372, arm64SubDelta), (388, arm64MulDelta), (416, arm64MulDelta)] 452 = true := by
  decide +kernel

def setup := span 0 15
def domainCall := span 15 1
def start := span 16 1
def compare := span 17 18
def hitCopy := span 35 7
def hitExit := span 42 1
def scanNext := span 43 3
def rewind := span 46 1
def subArgs := span 47 3
def subCall := span 50 1
def next := span 51 3
def batchArgs := span 54 3
def batchCall := span 57 1
def clear := span 58 4
def scaleArgs := span 62 3
def scaleCall := span 65 1
def weightArgs := span 66 3
def weightCall := span 69 1
def addArgs := span 70 3
def addCall := span 73 1
def copy := span 74 6
def advance := span 80 3
def exponent := span 83 3
def powerArgs := span 86 3
def powerCall := span 89 1
def minusArgs := span 90 3
def minusCall := span 93 1
def factorArgs := span 94 3
def factorCall := span 97 1
def reciprocal := span 98 3
def finishArgs := span 101 3
def finishCall := span 104 1
def leave := span 105 9

theorem partition :
    span 0 114 =
      (setup ++ domainCall ++ start ++ compare ++ hitCopy ++
        hitExit ++ scanNext ++ rewind ++ subArgs ++ subCall ++
        next ++ batchArgs ++ batchCall ++ clear ++ scaleArgs ++
        scaleCall ++ weightArgs ++ weightCall ++ addArgs ++ addCall ++
        copy ++ advance ++ exponent ++ powerArgs ++ powerCall ++
        minusArgs ++ minusCall ++ factorArgs ++ factorCall ++ reciprocal ++
        finishArgs ++ finishCall ++ leave) ∧
    arm64Calls = [60, 200, 228, 260, 276, 292, 356, 372, 388, 416] := by decide +kernel

end Crypto.Kzg.Evaluate.ARM64
