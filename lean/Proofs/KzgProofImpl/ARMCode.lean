import Models.KzgProofImplImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.Kzg.ProofImpl.ARM64

open Crypto.Kzg.ProofImpl.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open Arm64 (State Instr)
open Crypto.Keccak256.ARM64 (decodeChunk)

def span (start count : Nat) : List Instr :=
  (((arm64Instructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk (fun _ => 4) (byteLength arm64Instructions) 0 arm64Instructions)

theorem layout :
    linkedLayout decodeChunk (fun _ => 4) Crypto.Poly1305.ARM64.flow
      0 arm64Instructions [(76, arm64EvaluateDelta), (84, arm64DomainDelta), (108, arm64SubDelta), (128, arm64SubDelta), (156, arm64BatchDelta), (248, arm64QuotientDelta), (276, arm64MulDelta), (352, arm64LincombDelta)] 380 = true := by
  decide +kernel

def setup := span 0 19
def evaluateCall := span 19 1
def domainArgs := span 20 1
def domainCall := span 21 1
def start := span 22 1
def shiftArgs := span 23 4
def shiftCall := span 27 1
def denArgs := span 28 4
def denCall := span 32 1
def next := span 33 3
def batchArgs := span 36 3
def batchCall := span 39 1
def rewind := span 40 1
def probe := span 41 14
def hitArgs := span 55 7
def hitCall := span 62 1
def skip := span 63 1
def scaleArgs := span 64 5
def scaleCall := span 69 1
def advance := span 70 3
def linearArgs := span 73 15
def linearCall := span 88 1
def leave := span 89 7

theorem partition :
    span 0 96 =
      (setup ++ evaluateCall ++ domainArgs ++ domainCall ++ start ++
        shiftArgs ++ shiftCall ++ denArgs ++ denCall ++ next ++
        batchArgs ++ batchCall ++ rewind ++ probe ++ hitArgs ++
        hitCall ++ skip ++ scaleArgs ++ scaleCall ++ advance ++
        linearArgs ++ linearCall ++ leave) ∧
    arm64Calls = [76, 84, 108, 128, 156, 248, 276, 352] := by decide +kernel

end Crypto.Kzg.ProofImpl.ARM64
