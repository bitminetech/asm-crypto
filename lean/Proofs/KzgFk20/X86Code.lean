import Models.KzgFk20Image
import Proofs.P256PointMul.Code
import Proofs.KzgCellChallenge.X86Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.Kzg.Fk20.X86_64

open Crypto.Kzg.Fk20.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open X86
def decodeChunk (bytes : Array UInt8) : Option Instr :=
  (Crypto.P256.PointMul.X86_64.decodeChunk bytes).or do
    let i ← Crypto.Kzg.CellChallenge.X86_64.decodeBytes bytes 0
    guard (i.len = bytes.size)
    let .imulr .. := i.op | failure
    return i

def instructions (adx : Bool) := if adx then x86ADXInstructions else x86Instructions
def extendedDelta (adx : Bool) := if adx then x86ADXExtendedDelta else x86ExtendedDelta
def lincombDelta (adx : Bool) := if adx then x86ADXLincombDelta else x86LincombDelta
def rootsDelta (adx : Bool) := if adx then x86ADXRootsDelta else x86RootsDelta
def fftDelta (adx : Bool) := if adx then x86ADXFftDelta else x86FftDelta
def reversalDelta (adx : Bool) := if adx then x86ADXReversalDelta else x86ReversalDelta
def compressDelta (adx : Bool) := if adx then x86ADXCompressDelta else x86CompressDelta
def recordDelta (adx : Bool) := if adx then x86ADXRecordDelta else x86RecordDelta
def orderDelta (adx : Bool) := if adx then x86ADXOrderDelta else x86OrderDelta
def countDelta (adx : Bool) := if adx then x86ADXCountDelta else x86CountDelta
def strideDelta (adx : Bool) := if adx then x86ADXStrideDelta else x86StrideDelta

def span (adx : Bool) (start count : Nat) : List Instr :=
  ((((instructions adx).drop start).take count).mapM decodeChunk).getD []

def decodeAt (adx : Bool) := instructionAt (decodeSequence decodeChunk Instr.len (byteLength (instructions adx)) 0 (instructions adx))

theorem layout (adx : Bool) :
    linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow
      0 (instructions adx) [(46, extendedDelta adx), (155, lincombDelta adx), (387, rootsDelta adx), (415, fftDelta adx), (442, reversalDelta adx), (472, compressDelta adx)] 504 = true := by
  cases adx <;> decide +kernel

def setup (adx : Bool) := span adx 0 16
def extendedCall (adx : Bool) := span adx 16 1
def shiftStart := span false 17 1
def linearArgs := span false 18 22
def linearCall (adx : Bool) := span adx 40 1
def linearNext := span false 41 3
def padStart := span false 44 1
def pad := span false 45 44
def padNext := span false 89 3
def rootsArgs (adx : Bool) := span adx 92 3
def rootsCall (adx : Bool) := span adx 95 1
def fftArgs (adx : Bool) := span adx 96 3
def fftCall (adx : Bool) := span adx 99 1
def reversalArgs (adx : Bool) := span adx 100 3
def reversalCall (adx : Bool) := span adx 103 1
def proofStart := span false 104 1
def compressArgs := span false 105 4
def compressCall (adx : Bool) := span adx 109 1
def compressNext := span false 110 3
def leave := span false 113 8

theorem partition (adx : Bool) :
    span adx 0 121 =
      (setup adx ++ extendedCall adx ++ shiftStart ++ linearArgs ++ linearCall adx ++
        linearNext ++ padStart ++ pad ++ padNext ++ rootsArgs adx ++
        rootsCall adx ++ fftArgs adx ++ fftCall adx ++ reversalArgs adx ++ reversalCall adx ++
        proofStart ++ compressArgs ++ compressCall adx ++ compressNext ++ leave) ∧
    x86Calls = [46, 155, 387, 415, 442, 472] := by cases adx <;> decide +kernel

end Crypto.Kzg.Fk20.X86_64
