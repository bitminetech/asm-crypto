import Models.BlsSkToPkImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.BlsSkToPk.X86_64

open Crypto.BlsSkToPk.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open X86
open Crypto.P256.PointMul.X86_64 (decodeChunk)

theorem same_wrapper : x86ADXInstructions = x86Instructions ∧
    x86ADXSecretDelta = x86SecretDelta ∧ x86ADXMultiplyDelta = x86MultiplyDelta ∧
    x86ADXCompressDelta = x86CompressDelta ∧ x86ADXGeneratorDelta = x86GeneratorDelta ∧
    x86ADXOneDelta = x86OneDelta := by decide +kernel

def span (start count : Nat) : List Instr :=
  (((x86Instructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk Instr.len (byteLength x86Instructions) 0 x86Instructions)

theorem layout :
    linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow
      0 x86Instructions [(30, x86SecretDelta), (306, x86MultiplyDelta), (323, x86CompressDelta)] 350 = true := by
  decide +kernel

def capture := span 0 11
def secretCall := span 11 1
def gate := span 12 2
def generatorSetup := span 14 3
def generatorCopy := span 17 48
def oneSetup := span 65 2
def oneCopy := span 67 12
def mulArgs := span 79 3
def mulCall := span 82 1
def compressArgs := span 83 2
def compressCall := span 85 1
def success := span 86 1
def restore := span 87 8

theorem partition :
    x86Instructions.mapM decodeChunk = some
      (capture ++ secretCall ++ gate ++ generatorSetup ++ generatorCopy ++ oneSetup ++ oneCopy ++
        mulArgs ++ mulCall ++ compressArgs ++ compressCall ++ success ++ restore) ∧
    x86Calls = [30, 306, 323] := by decide +kernel

end Crypto.BlsSkToPk.X86_64
