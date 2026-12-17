import Models.KzgProofImplImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.Kzg.ProofImpl.RISCV64

open Crypto.Kzg.ProofImpl.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.P256.PointMul.RISCV64 (decodeChunk)

def span (start count : Nat) : List Op :=
  (((riscvInstructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk Op.width (byteLength riscvInstructions) 0 riscvInstructions)

theorem layout :
    linkedLayout decodeChunk Op.width Crypto.X25519.Invert.RISCV64.flow
      0 riscvInstructions [(60, riscvEvaluateDelta), (66, riscvDomainDelta), (92, riscvSubDelta), (112, riscvSubDelta), (148, riscvBatchDelta), (226, riscvQuotientDelta), (262, riscvMulDelta), (326, riscvLincombDelta)] 358 = true := by
  decide +kernel

def setup := span 0 27
def evaluateCall := span 27 1
def domainArgs := span 28 1
def domainCall := span 29 1
def start := span 30 1
def shiftArgs := span 31 6
def shiftCall := span 37 1
def denArgs := span 38 5
def denCall := span 43 1
def next := span 44 3
def batchArgs := span 47 6
def batchCall := span 53 1
def rewind := span 54 1
def probeStart := span 55 7
def probeWord := span 62 5
def probe := span 67 1
def hitArgs := span 68 10
def hitCall := span 78 1
def skip := span 79 1
def scaleArgs := span 80 9
def scaleCall := span 89 1
def advance := span 90 3
def linearArgs := span 93 19
def linearCall := span 112 1
def leave := span 113 15

theorem partition :
    span 0 128 =
      (setup ++ evaluateCall ++ domainArgs ++ domainCall ++ start ++
        shiftArgs ++ shiftCall ++ denArgs ++ denCall ++ next ++
        batchArgs ++ batchCall ++ rewind ++ probeStart ++ probeWord ++ probe ++ hitArgs ++
        hitCall ++ skip ++ scaleArgs ++ scaleCall ++ advance ++
        linearArgs ++ linearCall ++ leave) ∧
    riscvCalls = [60, 66, 92, 112, 148, 226, 262, 326] := by decide +kernel

end Crypto.Kzg.ProofImpl.RISCV64
