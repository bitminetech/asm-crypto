import Models.KzgFftImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.Kzg.Fft.X86_64

open Crypto.Kzg.Fft.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open X86

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  if bytes == #[0x49, 0xd3, 0xe9] then some ⟨.shift .shr .q (.reg .r9) .cl, 3⟩
  else if bytes == #[0x49, 0xd3, 0xe0] then some ⟨.shift .shl .q (.reg .r8) .cl, 3⟩
  else if bytes == #[0x49, 0xd3, 0xe1] then some ⟨.shift .shl .q (.reg .r9) .cl, 3⟩
  else if bytes == #[0x48, 0xd3, 0xe0] then some ⟨.shift .shl .q (.reg .rax) .cl, 3⟩
  else Crypto.P256.PointMul.X86_64.decodeChunk bytes

def instructions (adx : Bool) := if adx then x86ADXInstructions else x86Instructions
def reversalDelta (adx : Bool) := if adx then x86ADXReversalDelta else x86ReversalDelta
def subDelta (adx : Bool) := if adx then x86ADXSubDelta else x86SubDelta
def mulDelta (adx : Bool) := if adx then x86ADXMulDelta else x86MulDelta
def addDelta (adx : Bool) := if adx then x86ADXAddDelta else x86AddDelta
def strideDelta (adx : Bool) := if adx then x86ADXStrideDelta else x86StrideDelta

def span (adx : Bool) (start count : Nat) : List Instr :=
  ((((instructions adx).drop start).take count).mapM decodeChunk).getD []

def decodeAt (adx : Bool) := instructionAt (decodeSequence decodeChunk Instr.len (byteLength (instructions adx)) 0 (instructions adx))

theorem layout (adx : Bool) :
    linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow
      0 (instructions adx) [(33, reversalDelta adx), (174, mulDelta adx), (193, subDelta adx), (212, addDelta adx), (357, addDelta adx), (384, mulDelta adx)] 458 = true := by
  cases adx <;> decide +kernel

def setup (adx : Bool) := span adx 0 12
def reversalCall (adx : Bool) := span adx 12 1
def start := span false 13 3
def stageGuard := span false 16 2
def reset := span false 18 1
def indices := span false 19 20
def direction := span false 39 2
def invertIndex := span false 41 4
def productArgs := span false 45 4
def productCall (adx : Bool) := span adx 49 1
def diffArgs := span false 50 3
def diffCall (adx : Bool) := span adx 53 1
def sumArgs := span false 54 3
def sumCall (adx : Bool) := span adx 57 1
def copy := span false 58 9
def pairNext := span false 67 7
def stageNext := span false 74 3
def inverseGuard := span false 77 2
def halfWrite := span false 79 9
def doubleArgs := span false 88 3
def doubleCall (adx : Bool) := span adx 91 1
def scaleStart := span false 92 1
def scaleArgs := span false 93 5
def scaleCall (adx : Bool) := span adx 98 1
def scaleCopy := span false 99 11
def scaleNext := span false 110 3
def leave := span false 113 9

theorem partition (adx : Bool) :
    span adx 0 122 =
      (setup adx ++ reversalCall adx ++ start ++ stageGuard ++ reset ++
        indices ++ direction ++ invertIndex ++ productArgs ++ productCall adx ++
        diffArgs ++ diffCall adx ++ sumArgs ++ sumCall adx ++ copy ++
        pairNext ++ stageNext ++ inverseGuard ++ halfWrite ++ doubleArgs ++
        doubleCall adx ++ scaleStart ++ scaleArgs ++ scaleCall adx ++ scaleCopy ++
        scaleNext ++ leave) ∧
    x86Calls = [33, 174, 193, 212, 357, 384] := by cases adx <;> decide +kernel

end Crypto.Kzg.Fft.X86_64
