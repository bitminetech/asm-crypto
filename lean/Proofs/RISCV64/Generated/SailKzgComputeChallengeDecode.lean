import Proofs.RISCV64.Generated.SailKzgComputeChallengeDecode.Part0
import Proofs.RISCV64.Generated.SailKzgComputeChallengeDecode.Part1
import Proofs.RISCV64.Generated.SailKzgComputeChallengeDecode.Part2
import Proofs.RISCV64.Generated.SailKzgComputeChallengeDecode.Part3
import Proofs.RISCV64.Generated.SailKzgComputeChallengeDecode.Part4
import Proofs.RISCV64.Generated.SailKzgComputeChallengeDecode.Part5
import Proofs.RISCV64.Generated.SailKzgComputeChallengeDecode.Part6

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgComputeChallengeStarts : List Nat := kzgcomputechallengeDecodeStarts0 ++ (kzgcomputechallengeDecodeStarts1 ++ (kzgcomputechallengeDecodeStarts2 ++ (kzgcomputechallengeDecodeStarts3 ++ (kzgcomputechallengeDecodeStarts4 ++ (kzgcomputechallengeDecodeStarts5 ++ (kzgcomputechallengeDecodeStarts6))))))

theorem kzgcomputechallengeDecodeStartsComplete : some (List.range Crypto.Kzg.ComputeChallenge.riscvInstructions.length) = some checkedKzgComputeChallengeStarts := by
  decide +kernel

theorem kzgcomputechallengeDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgComputeChallengeStarts) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.ComputeChallenge.riscvInstructions) s off := by
  simp only [checkedKzgComputeChallengeStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · exact kzgcomputechallengeDecodePart0 s profile off h0
  · exact kzgcomputechallengeDecodePart1 s profile off h1
  · exact kzgcomputechallengeDecodePart2 s profile off h2
  · exact kzgcomputechallengeDecodePart3 s profile off h3
  · exact kzgcomputechallengeDecodePart4 s profile off h4
  · exact kzgcomputechallengeDecodePart5 s profile off h5
  · exact kzgcomputechallengeDecodePart6 s profile off h6

#print axioms kzgcomputechallengeDecodeStartsComplete
#print axioms kzgcomputechallengeDecodeAtStarts

end Crypto.RISCV64.SailPort
