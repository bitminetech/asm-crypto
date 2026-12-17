import Proofs.RISCV64.Generated.SailKzgComputeVerifyCellKzgProofBatchChallengeDecode.Part0
import Proofs.RISCV64.Generated.SailKzgComputeVerifyCellKzgProofBatchChallengeDecode.Part1
import Proofs.RISCV64.Generated.SailKzgComputeVerifyCellKzgProofBatchChallengeDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgComputeVerifyCellKzgProofBatchChallengeStarts : List Nat := kzgcomputeverifycellkzgproofbatchchallengeDecodeStarts0 ++ (kzgcomputeverifycellkzgproofbatchchallengeDecodeStarts1 ++ (kzgcomputeverifycellkzgproofbatchchallengeDecodeStarts2))

theorem kzgcomputeverifycellkzgproofbatchchallengeDecodeStartsComplete : some (List.range Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.riscvInstructions.length) = some checkedKzgComputeVerifyCellKzgProofBatchChallengeStarts := by
  decide +kernel

theorem kzgcomputeverifycellkzgproofbatchchallengeDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgComputeVerifyCellKzgProofBatchChallengeStarts) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.P256.PointMul.RISCV64.decodeChunk Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.riscvInstructions) s off := by
  simp only [checkedKzgComputeVerifyCellKzgProofBatchChallengeStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact kzgcomputeverifycellkzgproofbatchchallengeDecodePart0 s profile off h0
  · exact kzgcomputeverifycellkzgproofbatchchallengeDecodePart1 s profile off h1
  · exact kzgcomputeverifycellkzgproofbatchchallengeDecodePart2 s profile off h2

#print axioms kzgcomputeverifycellkzgproofbatchchallengeDecodeStartsComplete
#print axioms kzgcomputeverifycellkzgproofbatchchallengeDecodeAtStarts

end Crypto.RISCV64.SailPort
