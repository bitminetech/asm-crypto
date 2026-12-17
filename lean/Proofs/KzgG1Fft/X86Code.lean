import Models.KzgG1FftImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.Kzg.G1Fft.X86_64

open Crypto.Kzg.G1Fft.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open X86
open Crypto.P256.PointMul.X86_64 (decodeChunk)

def instructions (adx : Bool) := if adx then x86ADXInstructions else x86Instructions
def reversalDelta (adx : Bool) := if adx then x86ADXReversalDelta else x86ReversalDelta
def canonicalDelta (adx : Bool) := if adx then x86ADXCanonicalDelta else x86CanonicalDelta
def mulDelta (adx : Bool) := if adx then x86ADXMulDelta else x86MulDelta
def negDelta (adx : Bool) := if adx then x86ADXNegDelta else x86NegDelta
def addDelta (adx : Bool) := if adx then x86ADXAddDelta else x86AddDelta
def strideDelta (adx : Bool) := if adx then x86ADXStrideDelta else x86StrideDelta

def span (adx : Bool) (start count : Nat) : List Instr :=
  ((((instructions adx).drop start).take count).mapM decodeChunk).getD []

def decodeAt (adx : Bool) := instructionAt (decodeSequence decodeChunk Instr.len (byteLength (instructions adx)) 0 (instructions adx))


theorem layout (adx : Bool) :
    linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow
      0 (instructions adx) [(33, reversalDelta adx), (131, canonicalDelta adx), (154, mulDelta adx), (172, negDelta adx), (194, addDelta adx), (216, addDelta adx)] 295 = true := by
  cases adx <;> decide +kernel

def setup (adx : Bool) := span adx 0 11
def reversalCall (adx : Bool) := span adx 11 1
def start := span false 12 3
def stageGuard := span false 15 2
def reset := span false 17 1
def indices := span false 18 17
def canonicalCall (adx : Bool) := span adx 35 1
def productArgs := span false 36 3
def productCall (adx : Bool) := span adx 39 1
def negArgs := span false 40 2
def negCall (adx : Bool) := span adx 42 1
def diffArgs := span false 43 3
def diffCall (adx : Bool) := span adx 46 1
def sumArgs := span false 47 3
def sumCall (adx : Bool) := span adx 50 1
def copyStart := span false 51 2
def copy := span false 53 5
def pairNext := span false 58 3
def stageNext := span false 61 3
def leave := span false 64 9

theorem partition (adx : Bool) :
    span adx 0 73 =
      (setup adx ++ reversalCall adx ++ start ++ stageGuard ++ reset ++
        indices ++ canonicalCall adx ++ productArgs ++ productCall adx ++ negArgs ++
        negCall adx ++ diffArgs ++ diffCall adx ++ sumArgs ++ sumCall adx ++
        copyStart ++ copy ++ pairNext ++ stageNext ++ leave) ∧
    x86Calls = [33, 131, 154, 172, 194, 216] := by cases adx <;> decide +kernel

end Crypto.Kzg.G1Fft.X86_64
