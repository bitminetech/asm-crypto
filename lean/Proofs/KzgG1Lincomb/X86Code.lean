import Models.KzgG1LincombImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.Kzg.G1Lincomb.X86_64

open Crypto.Kzg.G1Lincomb.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open X86
open Crypto.P256.PointMul.X86_64 (decodeChunk)

def instructions (adx : Bool) := if adx then x86ADXInstructions else x86Instructions
def canonicalDelta (adx : Bool) := if adx then x86ADXCanonicalDelta else x86CanonicalDelta
def addDelta (adx : Bool) := if adx then x86ADXAddDelta else x86AddDelta
def infinityDelta (adx : Bool) := if adx then x86ADXInfinityDelta else x86InfinityDelta

def span (adx : Bool) (start count : Nat) : List Instr :=
  ((((instructions adx).drop start).take count).mapM decodeChunk).getD []

def decodeAt (adx : Bool) := instructionAt (decodeSequence decodeChunk Instr.len (byteLength (instructions adx)) 0 (instructions adx))


theorem layout (adx : Bool) :
    linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow
      0 (instructions adx) [(129, canonicalDelta adx), (317, addDelta adx), (393, addDelta adx), (449, addDelta adx), (507, addDelta adx), (571, addDelta adx)] 641 = true := by
  cases adx <;> decide +kernel

def setup (adx : Bool) := span adx 0 19
def initStart := span false 19 3
def initWord := span false 22 5
def initGuard := span false 27 2
def convertStart := span false 29 1
def convertArgs := span false 30 5
def canonicalCall (adx : Bool) := span adx 35 1
def convertNext := span false 36 3
def scanStart := span false 39 1
def scanWindow := span false 40 2
def scanDigit := span false 42 6
def scanNext := span false 48 3
def scanMore := span false 51 2
def scanEnd := span false 53 1
def clearStart := span false 54 3
def clearArgs := span false 57 4
def clearWord := span false 61 5
def clearNext := span false 66 3
def bucketStart := span false 69 1
def bucketDigit := span false 70 7
def bucketArgs := span false 77 7
def bucketCall (adx : Bool) := span adx 84 1
def bucketCopy := span false 85 2
def bucketWord := span false 87 5
def bucketNext := span false 92 3
def runningStart := span false 95 1
def runningArgs := span false 96 6
def runningCall (adx : Bool) := span adx 102 1
def runningCopy := span false 103 2
def runningWord := span false 105 5
def partialArgs := span false 110 4
def partialCall (adx : Bool) := span adx 114 1
def partialCopy := span false 115 2
def partialWord := span false 117 5
def runningNext := span false 122 2
def totalArgs := span false 124 4
def totalCall (adx : Bool) := span adx 128 1
def totalCopy := span false 129 2
def totalWord := span false 131 5
def totalGuard := span false 136 3
def twiceStart := span false 139 1
def twiceArgs := span false 140 4
def twiceCall (adx : Bool) := span adx 144 1
def twiceCopy := span false 145 2
def twiceWord := span false 147 5
def twiceNext := span false 152 2
def restart := span false 154 3
def success := span false 157 1
def leave := span false 158 8

theorem partition (adx : Bool) :
    span adx 0 166 =
      (setup adx ++ initStart ++ initWord ++ initGuard ++ convertStart ++
        convertArgs ++ canonicalCall adx ++ convertNext ++ scanStart ++ scanWindow ++
        scanDigit ++ scanNext ++ scanMore ++ scanEnd ++ clearStart ++
        clearArgs ++ clearWord ++ clearNext ++ bucketStart ++ bucketDigit ++
        bucketArgs ++ bucketCall adx ++ bucketCopy ++ bucketWord ++ bucketNext ++
        runningStart ++ runningArgs ++ runningCall adx ++ runningCopy ++ runningWord ++
        partialArgs ++ partialCall adx ++ partialCopy ++ partialWord ++ runningNext ++
        totalArgs ++ totalCall adx ++ totalCopy ++ totalWord ++ totalGuard ++
        twiceStart ++ twiceArgs ++ twiceCall adx ++ twiceCopy ++ twiceWord ++
        twiceNext ++ restart ++ success ++ leave) ∧
    x86Calls = [129, 317, 393, 449, 507, 571] := by cases adx <;> decide +kernel

end Crypto.Kzg.G1Lincomb.X86_64
