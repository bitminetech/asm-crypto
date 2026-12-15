import Models.BlsSkToPkImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.BlsSkToPk.RISCV64

open Crypto.BlsSkToPk.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.P256.PointMul.RISCV64 (decodeChunk)

def span (start count : Nat) : List Op :=
  (((riscvInstructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk Op.width (byteLength riscvInstructions) 0 riscvInstructions)

theorem layout :
    linkedLayout decodeChunk Op.width Crypto.X25519.Invert.RISCV64.flow
      0 riscvInstructions [(36, riscvSecretDelta), (118, riscvMultiplyDelta), (126, riscvCompressDelta)] 160 = true := by
  decide +kernel

def capture := span 0 18
def secretCall := span 18 1
def gate := span 19 1
def generatorSetup := span 20 5
def generatorCopy := span 25 6
def oneSetup := span 31 5
def oneCopy := span 36 6
def mulArgs := span 42 3
def mulCall := span 45 1
def compressArgs := span 46 2
def compressCall := span 48 1
def success := span 49 1
def restore := span 50 15

theorem partition :
    riscvInstructions.mapM decodeChunk = some
      (capture ++ secretCall ++ gate ++ generatorSetup ++ generatorCopy ++ oneSetup ++ oneCopy ++
        mulArgs ++ mulCall ++ compressArgs ++ compressCall ++ success ++ restore) ∧
    riscvCalls = [36, 118, 126] := by decide +kernel

end Crypto.BlsSkToPk.RISCV64
