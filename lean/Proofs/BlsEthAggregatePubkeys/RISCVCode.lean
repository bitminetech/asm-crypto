import Models.BlsEthAggregatePubkeysImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.BlsEthAggregatePubkeys.RISCV64

open Crypto.BlsEthAggregatePubkeys.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.P256.PointMul.RISCV64 (decodeChunk)

def span (start count : Nat) : List Op :=
  (((riscvInstructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk Op.width (byteLength riscvInstructions) 0 riscvInstructions)

theorem layout :
    linkedLayout decodeChunk Op.width Crypto.X25519.Invert.RISCV64.flow
      0 riscvInstructions [(32, riscvAggregateDelta), (42, riscvCompressDelta)] 76 = true := by
  decide +kernel

def capture := span 0 16
def aggregateCall := span 16 1
def gate := span 17 1
def compressArgs := span 18 2
def compressCall := span 20 1
def success := span 21 1
def restore := span 22 15

theorem partition :
    riscvInstructions.mapM decodeChunk = some
      (capture ++ aggregateCall ++ gate ++ compressArgs ++ compressCall ++ success ++ restore) ∧
    riscvCalls = [32, 42] := by decide +kernel

end Crypto.BlsEthAggregatePubkeys.RISCV64
