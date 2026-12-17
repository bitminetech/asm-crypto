import Models.KzgG1LincombImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.Kzg.G1Lincomb.ARM64

open Crypto.Kzg.G1Lincomb.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open Arm64 (State Instr)
open Crypto.Keccak256.ARM64 (decodeChunk)

def span (start count : Nat) : List Instr :=
  (((arm64Instructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk (fun _ => 4) (byteLength arm64Instructions) 0 arm64Instructions)


theorem layout :
    linkedLayout decodeChunk (fun _ => 4) Crypto.Poly1305.ARM64.flow
      0 arm64Instructions [(124, arm64CanonicalDelta), (276, arm64AddDelta), (340, arm64AddDelta), (384, arm64AddDelta), (436, arm64AddDelta), (492, arm64AddDelta)] 560 = true := by
  decide +kernel

def setup := span 0 19
def initStart := span 19 3
def initWord := span 22 5
def initGuard := span 27 1
def convertStart := span 28 1
def convertArgs := span 29 2
def canonicalCall := span 31 1
def convertNext := span 32 3
def scanStart := span 35 2
def scanWindow := span 37 2
def scanDigit := span 39 3
def scanNext := span 42 3
def scanMore := span 45 1
def scanEnd := span 46 1
def clearStart := span 47 2
def clearArgs := span 49 3
def clearWord := span 52 5
def clearNext := span 57 3
def bucketStart := span 60 1
def bucketDigit := span 61 3
def bucketArgs := span 64 5
def bucketCall := span 69 1
def bucketCopy := span 70 1
def bucketWord := span 71 5
def bucketNext := span 76 3
def runningStart := span 79 1
def runningArgs := span 80 5
def runningCall := span 85 1
def runningCopy := span 86 1
def runningWord := span 87 5
def partialArgs := span 92 4
def partialCall := span 96 1
def partialCopy := span 97 1
def partialWord := span 98 5
def runningNext := span 103 2
def totalArgs := span 105 4
def totalCall := span 109 1
def totalCopy := span 110 1
def totalWord := span 111 5
def totalGuard := span 116 1
def twiceStart := span 117 2
def twiceArgs := span 119 4
def twiceCall := span 123 1
def twiceCopy := span 124 1
def twiceWord := span 125 5
def twiceNext := span 130 2
def restart := span 132 1
def success := span 133 1
def leave := span 134 7

theorem partition :
    span 0 141 =
      (setup ++ initStart ++ initWord ++ initGuard ++ convertStart ++
        convertArgs ++ canonicalCall ++ convertNext ++ scanStart ++ scanWindow ++
        scanDigit ++ scanNext ++ scanMore ++ scanEnd ++ clearStart ++
        clearArgs ++ clearWord ++ clearNext ++ bucketStart ++ bucketDigit ++
        bucketArgs ++ bucketCall ++ bucketCopy ++ bucketWord ++ bucketNext ++
        runningStart ++ runningArgs ++ runningCall ++ runningCopy ++ runningWord ++
        partialArgs ++ partialCall ++ partialCopy ++ partialWord ++ runningNext ++
        totalArgs ++ totalCall ++ totalCopy ++ totalWord ++ totalGuard ++
        twiceStart ++ twiceArgs ++ twiceCall ++ twiceCopy ++ twiceWord ++
        twiceNext ++ restart ++ success ++ leave) ∧
    arm64Calls = [124, 276, 340, 384, 436, 492] := by decide +kernel

end Crypto.Kzg.G1Lincomb.ARM64
