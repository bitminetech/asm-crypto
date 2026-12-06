import Proofs.RISCV64.Generated.SailKzgCellChallengeProbeDecode.Part0
import Proofs.RISCV64.Generated.SailKzgCellChallengeProbeDecode.Part1
import Proofs.RISCV64.Generated.SailKzgCellChallengeProbeDecode.Part2
import Proofs.RISCV64.Generated.SailKzgCellChallengeProbeDecode.Part3
import Proofs.RISCV64.Generated.SailKzgCellChallengeProbeDecode.Part4
import Proofs.RISCV64.Generated.SailKzgCellChallengeProbeDecode.Part5
import Proofs.RISCV64.Generated.SailKzgCellChallengeProbeDecode.Part6
import Proofs.RISCV64.Generated.SailKzgCellChallengeProbeDecode.Part7
import Proofs.RISCV64.Generated.SailKzgCellChallengeProbeDecode.Part8

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgCellChallengeProbeStarts : List Nat := kzgcellchallengeprobeDecodeStarts0 ++ (kzgcellchallengeprobeDecodeStarts1 ++ (kzgcellchallengeprobeDecodeStarts2 ++ (kzgcellchallengeprobeDecodeStarts3 ++ (kzgcellchallengeprobeDecodeStarts4 ++ (kzgcellchallengeprobeDecodeStarts5 ++ (kzgcellchallengeprobeDecodeStarts6 ++ (kzgcellchallengeprobeDecodeStarts7 ++ (kzgcellchallengeprobeDecodeStarts8))))))))

theorem kzgcellchallengeprobeDecodeStartsComplete : some (List.range Crypto.Kzg.CellChallenge.RISCV64.probeInstructions.length) = some checkedKzgCellChallengeProbeStarts := by
  decide +kernel

theorem kzgcellchallengeprobeDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgCellChallengeProbeStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.probeInstructions) s off := by
  simp only [checkedKzgCellChallengeProbeStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact kzgcellchallengeprobeDecodePart0 s profile off h0
  · exact kzgcellchallengeprobeDecodePart1 s profile off h1
  · exact kzgcellchallengeprobeDecodePart2 s profile off h2
  · exact kzgcellchallengeprobeDecodePart3 s profile off h3
  · exact kzgcellchallengeprobeDecodePart4 s profile off h4
  · exact kzgcellchallengeprobeDecodePart5 s profile off h5
  · exact kzgcellchallengeprobeDecodePart6 s profile off h6
  · exact kzgcellchallengeprobeDecodePart7 s profile off h7
  · exact kzgcellchallengeprobeDecodePart8 s profile off h8

#print axioms kzgcellchallengeprobeDecodeStartsComplete
#print axioms kzgcellchallengeprobeDecodeAtStarts

end Crypto.RISCV64.SailPort
