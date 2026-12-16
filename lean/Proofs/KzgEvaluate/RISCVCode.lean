import Models.KzgEvaluateImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.Kzg.Evaluate.RISCV64

open Crypto.Kzg.Evaluate.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.P256.PointMul.RISCV64 (decodeChunk)

def span (start count : Nat) : List Op :=
  (((riscvInstructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk Op.width (byteLength riscvInstructions) 0 riscvInstructions)

theorem layout :
    linkedLayout decodeChunk Op.width Crypto.X25519.Invert.RISCV64.flow
      0 riscvInstructions [(54, riscvDomainDelta), (146, riscvSubDelta), (170, riscvBatchDelta), (204, riscvMulDelta), (218, riscvMulDelta), (228, riscvAddDelta), (280, riscvPowerDelta), (290, riscvSubDelta), (300, riscvMulDelta), (322, riscvMulDelta)] 356 = true := by
  decide +kernel

def setup := span 0 23
def domainCall := span 23 1
def start := span 24 1
def compare := span 25 19
def hitCopy := span 44 10
def hitExit := span 54 1
def scanNext := span 55 3
def rewind := span 58 1
def subArgs := span 59 4
def subCall := span 63 1
def next := span 64 3
def batchArgs := span 67 4
def batchCall := span 71 1
def clear := span 72 5
def scaleArgs := span 77 4
def scaleCall := span 81 1
def weightArgs := span 82 4
def weightCall := span 86 1
def addArgs := span 87 3
def addCall := span 90 1
def copy := span 91 8
def advance := span 99 3
def exponent := span 102 5
def powerArgs := span 107 3
def powerCall := span 110 1
def minusArgs := span 111 3
def minusCall := span 114 1
def factorArgs := span 115 3
def factorCall := span 118 1
def reciprocal := span 119 6
def finishArgs := span 125 3
def finishCall := span 128 1
def leave := span 129 16

theorem partition :
    span 0 145 =
      (setup ++ domainCall ++ start ++ compare ++ hitCopy ++
        hitExit ++ scanNext ++ rewind ++ subArgs ++ subCall ++
        next ++ batchArgs ++ batchCall ++ clear ++ scaleArgs ++
        scaleCall ++ weightArgs ++ weightCall ++ addArgs ++ addCall ++
        copy ++ advance ++ exponent ++ powerArgs ++ powerCall ++
        minusArgs ++ minusCall ++ factorArgs ++ factorCall ++ reciprocal ++
        finishArgs ++ finishCall ++ leave) ∧
    riscvCalls = [54, 146, 170, 204, 218, 228, 280, 290, 300, 322] := by decide +kernel

end Crypto.Kzg.Evaluate.RISCV64
