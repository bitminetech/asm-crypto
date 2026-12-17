import Models.KzgG1FftImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.Kzg.G1Fft.ARM64

open Crypto.Kzg.G1Fft.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open Arm64 (State Instr)
open Crypto.Keccak256.ARM64 (decodeChunk)

def span (start count : Nat) : List Instr :=
  (((arm64Instructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk (fun _ => 4) (byteLength arm64Instructions) 0 arm64Instructions)


theorem layout :
    linkedLayout decodeChunk (fun _ => 4) Crypto.Poly1305.ARM64.flow
      0 arm64Instructions [(52, arm64ReversalDelta), (104, arm64CanonicalDelta), (132, arm64MulDelta), (144, arm64NegDelta), (160, arm64AddDelta), (176, arm64AddDelta)] 264 = true := by
  decide +kernel

def setup := span 0 13
def reversalCall := span 13 1
def start := span 14 2
def stageGuard := span 16 1
def reset := span 17 1
def indices := span 18 8
def canonicalCall := span 26 1
def productArgs := span 27 6
def productCall := span 33 1
def negArgs := span 34 2
def negCall := span 36 1
def diffArgs := span 37 3
def diffCall := span 40 1
def sumArgs := span 41 3
def sumCall := span 44 1
def copyStart := span 45 2
def copy := span 47 5
def pairNext := span 52 3
def stageNext := span 55 3
def leave := span 58 9

theorem partition :
    span 0 67 =
      (setup ++ reversalCall ++ start ++ stageGuard ++ reset ++
        indices ++ canonicalCall ++ productArgs ++ productCall ++ negArgs ++
        negCall ++ diffArgs ++ diffCall ++ sumArgs ++ sumCall ++
        copyStart ++ copy ++ pairNext ++ stageNext ++ leave) ∧
    arm64Calls = [52, 104, 132, 144, 160, 176] := by decide +kernel

end Crypto.Kzg.G1Fft.ARM64
