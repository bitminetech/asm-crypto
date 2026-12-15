import Models.KzgBatchInverseImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.Kzg.BatchInverse.RISCV64

open Crypto.Kzg.BatchInverse.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.P256.PointMul.RISCV64 (decodeChunk)

def span (start count : Nat) : List Op :=
  (((riscvInstructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk Op.width (byteLength riscvInstructions) 0 riscvInstructions)

theorem layout :
    linkedLayout decodeChunk Op.width Crypto.X25519.Invert.RISCV64.flow
      0 riscvInstructions [(150, riscvMulDelta), (178, riscvInverseDelta), (254, riscvMulDelta), (288, riscvMulDelta)] 340 = true := by
  decide +kernel

def init := span 0 29
def gate := span 29 1
def forwardBody := span 30 19
def forwardArgs := span 49 3
def forwardCall := span 52 1
def saveProduct := span 53 8
def forwardStep := span 61 2
def inverseArgs := span 63 2
def inverseCall := span 65 1
def backGate := span 66 1
def lookup := span 67 12
def skipZero := span 79 5
def outputArgs := span 84 3
def outputCall := span 87 1
def saveOutput := span 88 8
def suffixArgs := span 96 3
def suffixCall := span 99 1
def backStep := span 100 9
def restore := span 109 16

theorem partition :
    span 0 125 =
      (init ++ gate ++ forwardBody ++ forwardArgs ++ forwardCall ++
        saveProduct ++ forwardStep ++ inverseArgs ++ inverseCall ++ backGate ++
        lookup ++ skipZero ++ outputArgs ++ outputCall ++ saveOutput ++
        suffixArgs ++ suffixCall ++ backStep ++ restore) ∧
    riscvCalls = [150, 178, 254, 288] := by decide +kernel

end Crypto.Kzg.BatchInverse.RISCV64
