import Models.BlsEthAggregatePubkeysImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.BlsEthAggregatePubkeys.X86_64

open Crypto.BlsEthAggregatePubkeys.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open X86
open Crypto.P256.PointMul.X86_64 (decodeChunk)

theorem same_wrapper : x86ADXInstructions = x86Instructions ∧
    x86ADXAggregateDelta = x86AggregateDelta ∧ x86ADXCompressDelta = x86CompressDelta := by
  decide +kernel

def span (start count : Nat) : List Instr :=
  (((x86Instructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk Instr.len (byteLength x86Instructions) 0 x86Instructions)

theorem layout :
    linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow
      0 x86Instructions [(24, x86AggregateDelta), (42, x86CompressDelta)] 69 = true := by
  decide +kernel

def capture := span 0 9
def aggregateCall := span 9 1
def gate := span 10 2
def compressArgs := span 12 2
def compressCall := span 14 1
def success := span 15 1
def restore := span 16 8

theorem partition :
    x86Instructions.mapM decodeChunk = some
      (capture ++ aggregateCall ++ gate ++ compressArgs ++ compressCall ++ success ++ restore) ∧
    x86Calls = [24, 42] := by decide +kernel

end Crypto.BlsEthAggregatePubkeys.X86_64
