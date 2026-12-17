import Models.KzgG1LincombImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.Kzg.G1Lincomb.RISCV64

open Crypto.Kzg.G1Lincomb.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.P256.PointMul.RISCV64 (decodeChunk)

def span (start count : Nat) : List Op :=
  (((riscvInstructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk Op.width (byteLength riscvInstructions) 0 riscvInstructions)


theorem layout :
    linkedLayout decodeChunk Op.width Crypto.X25519.Invert.RISCV64.flow
      0 riscvInstructions [(122, riscvCanonicalDelta), (268, riscvAddDelta), (326, riscvAddDelta), (368, riscvAddDelta), (416, riscvAddDelta), (464, riscvAddDelta)] 534 = true := by
  decide +kernel

def setup := span 0 26
def initStart := span 26 4
def initWord := span 30 7
def initGuard := span 37 1
def convertStart := span 38 1
def convertArgs := span 39 3
def canonicalCall := span 42 1
def convertNext := span 43 2
def scanStart := span 45 3
def scanWindow := span 48 2
def scanDigit := span 50 5
def scanNext := span 55 2
def scanMore := span 57 1
def scanEnd := span 58 1
def clearStart := span 59 3
def clearArgs := span 62 4
def clearWord := span 66 7
def clearNext := span 73 3
def bucketStart := span 76 1
def bucketDigit := span 77 5
def bucketArgs := span 82 7
def bucketCall := span 89 1
def bucketCopy := span 90 1
def bucketWord := span 91 7
def bucketNext := span 98 2
def runningStart := span 100 1
def runningArgs := span 101 6
def runningCall := span 107 1
def runningCopy := span 108 1
def runningWord := span 109 7
def partialArgs := span 116 4
def partialCall := span 120 1
def partialCopy := span 121 1
def partialWord := span 122 7
def runningNext := span 129 2
def totalArgs := span 131 4
def totalCall := span 135 1
def totalCopy := span 136 1
def totalWord := span 137 7
def totalGuard := span 144 1
def twiceStart := span 145 2
def twiceArgs := span 147 4
def twiceCall := span 151 1
def twiceCopy := span 152 1
def twiceWord := span 153 7
def twiceNext := span 160 2
def restart := span 162 1
def success := span 163 1
def leave := span 164 15

theorem partition :
    span 0 179 =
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
    riscvCalls = [122, 268, 326, 368, 416, 464] := by decide +kernel

end Crypto.Kzg.G1Lincomb.RISCV64
