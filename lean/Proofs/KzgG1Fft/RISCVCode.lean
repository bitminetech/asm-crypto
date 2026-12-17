import Models.KzgG1FftImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.Kzg.G1Fft.RISCV64

open Crypto.Kzg.G1Fft.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.P256.PointMul.RISCV64 (decodeChunk)

def span (start count : Nat) : List Op :=
  (((riscvInstructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk Op.width (byteLength riscvInstructions) 0 riscvInstructions)


theorem layout :
    linkedLayout decodeChunk Op.width Crypto.X25519.Invert.RISCV64.flow
      0 riscvInstructions [(44, riscvReversalDelta), (108, riscvCanonicalDelta), (118, riscvMulDelta), (126, riscvNegDelta), (136, riscvAddDelta), (146, riscvAddDelta)] 222 = true := by
  decide +kernel

def setup := span 0 19
def reversalCall := span 19 1
def start := span 20 2
def stageGuard := span 22 1
def reset := span 23 1
def indices := span 24 14
def canonicalCall := span 38 1
def productArgs := span 39 3
def productCall := span 42 1
def negArgs := span 43 2
def negCall := span 45 1
def diffArgs := span 46 3
def diffCall := span 49 1
def sumArgs := span 50 3
def sumCall := span 53 1
def copyStart := span 54 2
def copy := span 56 5
def pairNext := span 61 3
def stageNext := span 64 3
def leave := span 67 16

theorem partition :
    span 0 83 =
      (setup ++ reversalCall ++ start ++ stageGuard ++ reset ++
        indices ++ canonicalCall ++ productArgs ++ productCall ++ negArgs ++
        negCall ++ diffArgs ++ diffCall ++ sumArgs ++ sumCall ++
        copyStart ++ copy ++ pairNext ++ stageNext ++ leave) ∧
    riscvCalls = [44, 108, 118, 126, 136, 146] := by decide +kernel

end Crypto.Kzg.G1Fft.RISCV64
