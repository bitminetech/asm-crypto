import Models.KzgComputeVerifyCellKzgProofBatchChallengeImage
import Proofs.P256PointMul.Code
import Proofs.BlsG1Decode.NativeLayout

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.P256.PointMul.RISCV64 (decodeChunk)

def span (start count : Nat) : List Op :=
  (((riscvInstructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk Op.width (byteLength riscvInstructions) 0 riscvInstructions)

def site (pc : Nat) : Option (Nat × Crypto.HMACSHA256.Flow) := do
  let op ← decodeAt pc
  return (Op.width op, ← Crypto.X25519.Invert.RISCV64.flow pc op)

theorem layout :
    Crypto.BlsG1Decode.checkedLayout site (byteLength riscvInstructions)
      [(riscvValidateCall, riscvValidateDelta), (riscvIndicesCall, riscvIndicesDelta), (riscvProofCall, riscvValidateDelta), (riscvParseCall, riscvParseDelta), (riscvHashCall, riscvHashDelta), (riscvEncodeCall, riscvEncodeDelta)]
      [420, 452, 484, 516, 548, 580] = true := by
  decide +kernel

end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
