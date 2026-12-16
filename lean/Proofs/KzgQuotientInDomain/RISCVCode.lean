import Models.KzgQuotientInDomainImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.Kzg.QuotientInDomain.RISCV64

open Crypto.Kzg.QuotientInDomain.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.P256.PointMul.RISCV64 (decodeChunk)

def span (start count : Nat) : List Op :=
  (((riscvInstructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk Op.width (byteLength riscvInstructions) 0 riscvInstructions)

theorem layout :
    linkedLayout decodeChunk Op.width Crypto.X25519.Invert.RISCV64.flow
      0 riscvInstructions [(56, riscvDomainDelta), (72, riscvSubDelta), (86, riscvMulDelta), (110, riscvBatchDelta), (148, riscvSubDelta), (158, riscvMulDelta), (172, riscvMulDelta), (182, riscvAddDelta)] 248 = true := by
  decide +kernel

def setup := span 0 24
def domainCall := span 24 1
def start := span 25 1
def subArgs := span 26 4
def subCall := span 30 1
def mulArgs := span 31 4
def mulCall := span 35 1
def next := span 36 3
def batchArgs := span 39 4
def batchCall := span 43 1
def clear := span 44 5
def diffArgs := span 49 6
def diffCall := span 55 1
def scaleArgs := span 56 3
def scaleCall := span 59 1
def weightArgs := span 60 4
def weightCall := span 64 1
def addArgs := span 65 3
def addCall := span 68 1
def copy := span 69 8
def advance := span 77 3
def finish := span 80 16

theorem partition :
    span 0 96 =
      (setup ++ domainCall ++ start ++ subArgs ++ subCall ++
        mulArgs ++ mulCall ++ next ++ batchArgs ++ batchCall ++
        clear ++ diffArgs ++ diffCall ++ scaleArgs ++ scaleCall ++
        weightArgs ++ weightCall ++ addArgs ++ addCall ++ copy ++
        advance ++ finish) ∧
    riscvCalls = [56, 72, 86, 110, 148, 158, 172, 182] := by decide +kernel

end Crypto.Kzg.QuotientInDomain.RISCV64
