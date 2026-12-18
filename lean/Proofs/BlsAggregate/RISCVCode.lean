import Models.BlsAggregateImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.BlsAggregate.RISCV64

open Crypto.BlsAggregate.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)

def span (start count : Nat) : List Op :=
  (((riscvInstructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk Op.width (byteLength riscvInstructions) 0 riscvInstructions)

theorem layout :
    linkedLayout decodeChunk Op.width Crypto.AES128CTR.RISCV64.flow
      0 riscvInstructions [(190, riscvUncompressDelta), (202, riscvAddDelta),
        (226, riscvCompressDelta)] 296 = true := by
  decide +kernel

def capture := span 0 19
def setup := span 19 37
def parseArgs := span 56 2
def parseCall := span 58 1
def gate := span 59 1
def addArgs := span 60 3
def addCall := span 63 1
def exchange := span 64 3
def iterate := span 67 3
def compressArgs := span 70 2
def compressCall := span 72 1
def success := span 73 2
def emptyList := span 75 2
def invalidSignature := span 77 1
def restore := span 78 15

theorem partition :
    span 0 93 =
      (capture ++ setup ++ parseArgs ++ parseCall ++ gate ++ addArgs ++ addCall ++
        exchange ++ iterate ++ compressArgs ++ compressCall ++ success ++ emptyList ++
        invalidSignature ++ restore) ∧ riscvCalls = [190, 202, 226] := by decide +kernel

#print axioms layout
#print axioms partition

end Crypto.BlsAggregate.RISCV64
