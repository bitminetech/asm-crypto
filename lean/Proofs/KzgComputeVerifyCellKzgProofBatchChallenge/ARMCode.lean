import Models.KzgComputeVerifyCellKzgProofBatchChallengeImage
import Proofs.P256PointMul.Code
import Proofs.BlsG1Decode.NativeLayout

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open Arm64 (State Instr)
open Crypto.Keccak256.ARM64 (decodeChunk)

def span (start count : Nat) : List Instr :=
  (((arm64Instructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk (fun _ => 4) (byteLength arm64Instructions) 0 arm64Instructions)

def site (pc : Nat) : Option (Nat × Crypto.HMACSHA256.Flow) := do
  let op ← decodeAt pc
  return ((fun _ => 4) op, ← Crypto.Poly1305.ARM64.flow pc op)

theorem layout :
    Crypto.BlsG1Decode.checkedLayout site (byteLength arm64Instructions)
      [(arm64ValidateCall, arm64ValidateDelta), (arm64IndicesCall, arm64IndicesDelta), (arm64ProofCall, arm64ValidateDelta), (arm64ParseCall, arm64ParseDelta), (arm64HashCall, arm64HashDelta), (arm64EncodeCall, arm64EncodeDelta)]
      [460, 492, 524, 556, 588, 620] = true := by
  decide +kernel

end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
