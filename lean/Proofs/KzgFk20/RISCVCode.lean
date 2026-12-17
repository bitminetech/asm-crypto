import Models.KzgFk20Image
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.Kzg.Fk20.RISCV64

open Crypto.Kzg.Fk20.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.P256.PointMul.RISCV64 (decodeChunk)

def span (start count : Nat) : List Op :=
  (((riscvInstructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk Op.width (byteLength riscvInstructions) 0 riscvInstructions)

theorem layout :
    linkedLayout decodeChunk Op.width Crypto.X25519.Invert.RISCV64.flow
      0 riscvInstructions [(50, riscvExtendedDelta), (140, riscvLincombDelta), (288, riscvRootsDelta), (314, riscvFftDelta), (336, riscvReversalDelta), (362, riscvCompressDelta)] 404 = true := by
  decide +kernel

def setup := span 0 24
def extendedCall := span 24 1
def shiftStart := span 25 3
def linearArgs := span 28 25
def linearCall := span 53 1
def linearNext := span 54 3
def padStart := span 57 1
def padX := span 58 8
def copyX := span 66 6
def padY := span 72 5
def copyY := span 77 6
def padZ := span 83 2
def zeroZ := span 85 4
def padNext := span 89 3
def rootsArgs := span 92 6
def rootsCall := span 98 1
def fftArgs := span 99 6
def fftCall := span 105 1
def reversalArgs := span 106 5
def reversalCall := span 111 1
def proofStart := span 112 1
def compressArgs := span 113 6
def compressCall := span 119 1
def compressNext := span 120 3
def leave := span 123 15

theorem partition :
    span 0 138 =
      (setup ++ extendedCall ++ shiftStart ++ linearArgs ++ linearCall ++
        linearNext ++ padStart ++ padX ++ copyX ++ padY ++
        copyY ++ padZ ++ zeroZ ++ padNext ++ rootsArgs ++
        rootsCall ++ fftArgs ++ fftCall ++ reversalArgs ++ reversalCall ++
        proofStart ++ compressArgs ++ compressCall ++ compressNext ++ leave) ∧
    riscvCalls = [50, 140, 288, 314, 336, 362] := by decide +kernel

end Crypto.Kzg.Fk20.RISCV64
