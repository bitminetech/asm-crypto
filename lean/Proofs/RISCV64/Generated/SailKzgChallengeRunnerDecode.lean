import Proofs.RISCV64.Generated.SailKzgChallengeRunnerDecode.Part0
import Proofs.RISCV64.Generated.SailKzgChallengeRunnerDecode.Part1
import Proofs.RISCV64.Generated.SailKzgChallengeRunnerDecode.Part2
import Proofs.RISCV64.Generated.SailKzgChallengeRunnerDecode.Part3
import Proofs.RISCV64.Generated.SailKzgChallengeRunnerDecode.Part4

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgChallengeRunnerStarts : List Nat := kzgchallengerunnerDecodeStarts0 ++ (kzgchallengerunnerDecodeStarts1 ++ (kzgchallengerunnerDecodeStarts2 ++ (kzgchallengerunnerDecodeStarts3 ++ (kzgchallengerunnerDecodeStarts4))))

theorem kzgchallengerunnerDecodeStartsComplete : some (List.range Crypto.Kzg.Challenge.RISCV64.runnerInstructions.length) = some checkedKzgChallengeRunnerStarts := by
  decide +kernel

theorem kzgchallengerunnerDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgChallengeRunnerStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.Challenge.RISCV64.runnerInstructions) s off := by
  simp only [checkedKzgChallengeRunnerStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4
  · exact kzgchallengerunnerDecodePart0 s profile off h0
  · exact kzgchallengerunnerDecodePart1 s profile off h1
  · exact kzgchallengerunnerDecodePart2 s profile off h2
  · exact kzgchallengerunnerDecodePart3 s profile off h3
  · exact kzgchallengerunnerDecodePart4 s profile off h4

#print axioms kzgchallengerunnerDecodeStartsComplete
#print axioms kzgchallengerunnerDecodeAtStarts

end Crypto.RISCV64.SailPort
