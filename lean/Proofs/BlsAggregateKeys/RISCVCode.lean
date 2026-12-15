import Models.BlsAggregateKeysImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.BlsAggregateKeys.RISCV64

open Crypto.BlsAggregateKeys.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.P256.PointMul.RISCV64 (decodeChunk)

def span (start count : Nat) : List Op :=
  (((riscvInstructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk Op.width (byteLength riscvInstructions) 0 riscvInstructions)

theorem layout :
    linkedLayout decodeChunk Op.width Crypto.X25519.Invert.RISCV64.flow
      0 riscvInstructions [(138, riscvValidateDelta), (150, riscvAddDelta)] 236 = true := by
  decide +kernel

def capture := span 0 19
def setup := span 19 29
def validateArgs := span 48 2
def validateCall := span 50 1
def gate := span 51 1
def addArgs := span 52 3
def addCall := span 55 1
def copyNext := span 56 8
def iterate := span 64 3
def commit := span 67 10
def restore := span 77 15
def emptyList := span 92 2

theorem partition :
    span 0 94 =
      (capture ++ setup ++ validateArgs ++ validateCall ++ gate ++ addArgs ++
        addCall ++ copyNext ++ iterate ++ commit ++ restore ++ emptyList) ∧
    riscvCalls = [138, 150] := by decide +kernel

end Crypto.BlsAggregateKeys.RISCV64
