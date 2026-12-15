import Models.BlsEthAggregatePubkeysImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.BlsEthAggregatePubkeys.ARM64

open Crypto.BlsEthAggregatePubkeys.Image
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open Arm64 (State Instr)
open Crypto.Keccak256.ARM64 (decodeChunk)

def span (start count : Nat) : List Instr :=
  (((arm64Instructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk (fun _ => 4) (byteLength arm64Instructions) 0 arm64Instructions)

theorem layout :
    linkedLayout decodeChunk (fun _ => 4) Crypto.Poly1305.ARM64.flow
      0 arm64Instructions [(40, arm64AggregateDelta), (56, arm64CompressDelta)] 92 = true := by
  decide +kernel

def capture := span 0 10
def aggregateCall := span 10 1
def gate := span 11 1
def compressArgs := span 12 2
def compressCall := span 14 1
def success := span 15 1
def restore := span 16 8

theorem partition :
    arm64Instructions.mapM decodeChunk = some
      (capture ++ aggregateCall ++ gate ++ compressArgs ++ compressCall ++ success ++ restore) ∧
    arm64Calls = [40, 56] := by decide +kernel

end Crypto.BlsEthAggregatePubkeys.ARM64
