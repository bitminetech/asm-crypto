import Proofs.RISCV64.Generated.SailKzgChallengeProbeDecode.Part0
import Proofs.RISCV64.Generated.SailKzgChallengeProbeDecode.Part1
import Proofs.RISCV64.Generated.SailKzgChallengeProbeDecode.Part2
import Proofs.RISCV64.Generated.SailKzgChallengeProbeDecode.Part3
import Proofs.RISCV64.Generated.SailKzgChallengeProbeDecode.Part4

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgChallengeProbeStarts : List Nat := kzgchallengeprobeDecodeStarts0 ++ (kzgchallengeprobeDecodeStarts1 ++ (kzgchallengeprobeDecodeStarts2 ++ (kzgchallengeprobeDecodeStarts3 ++ (kzgchallengeprobeDecodeStarts4))))

theorem kzgchallengeprobeDecodeStartsComplete : some (List.range Crypto.Kzg.Challenge.RISCV64.probeInstructions.length) = some checkedKzgChallengeProbeStarts := by
  decide +kernel

theorem kzgchallengeprobeDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgChallengeProbeStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.Challenge.RISCV64.probeInstructions) s off := by
  simp only [checkedKzgChallengeProbeStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4
  · exact kzgchallengeprobeDecodePart0 s profile off h0
  · exact kzgchallengeprobeDecodePart1 s profile off h1
  · exact kzgchallengeprobeDecodePart2 s profile off h2
  · exact kzgchallengeprobeDecodePart3 s profile off h3
  · exact kzgchallengeprobeDecodePart4 s profile off h4

#print axioms kzgchallengeprobeDecodeStartsComplete
#print axioms kzgchallengeprobeDecodeAtStarts

end Crypto.RISCV64.SailPort
