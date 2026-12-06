import Proofs.RISCV64.Generated.SailKzgCellChallengeRunnerDecode.Part0
import Proofs.RISCV64.Generated.SailKzgCellChallengeRunnerDecode.Part1
import Proofs.RISCV64.Generated.SailKzgCellChallengeRunnerDecode.Part2
import Proofs.RISCV64.Generated.SailKzgCellChallengeRunnerDecode.Part3
import Proofs.RISCV64.Generated.SailKzgCellChallengeRunnerDecode.Part4
import Proofs.RISCV64.Generated.SailKzgCellChallengeRunnerDecode.Part5
import Proofs.RISCV64.Generated.SailKzgCellChallengeRunnerDecode.Part6
import Proofs.RISCV64.Generated.SailKzgCellChallengeRunnerDecode.Part7
import Proofs.RISCV64.Generated.SailKzgCellChallengeRunnerDecode.Part8

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgCellChallengeRunnerStarts : List Nat := kzgcellchallengerunnerDecodeStarts0 ++ (kzgcellchallengerunnerDecodeStarts1 ++ (kzgcellchallengerunnerDecodeStarts2 ++ (kzgcellchallengerunnerDecodeStarts3 ++ (kzgcellchallengerunnerDecodeStarts4 ++ (kzgcellchallengerunnerDecodeStarts5 ++ (kzgcellchallengerunnerDecodeStarts6 ++ (kzgcellchallengerunnerDecodeStarts7 ++ (kzgcellchallengerunnerDecodeStarts8))))))))

theorem kzgcellchallengerunnerDecodeStartsComplete : some (List.range Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions.length) = some checkedKzgCellChallengeRunnerStarts := by
  decide +kernel

theorem kzgcellchallengerunnerDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgCellChallengeRunnerStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.CellChallenge.RISCV64.runnerInstructions) s off := by
  simp only [checkedKzgCellChallengeRunnerStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact kzgcellchallengerunnerDecodePart0 s profile off h0
  · exact kzgcellchallengerunnerDecodePart1 s profile off h1
  · exact kzgcellchallengerunnerDecodePart2 s profile off h2
  · exact kzgcellchallengerunnerDecodePart3 s profile off h3
  · exact kzgcellchallengerunnerDecodePart4 s profile off h4
  · exact kzgcellchallengerunnerDecodePart5 s profile off h5
  · exact kzgcellchallengerunnerDecodePart6 s profile off h6
  · exact kzgcellchallengerunnerDecodePart7 s profile off h7
  · exact kzgcellchallengerunnerDecodePart8 s profile off h8

#print axioms kzgcellchallengerunnerDecodeStartsComplete
#print axioms kzgcellchallengerunnerDecodeAtStarts

end Crypto.RISCV64.SailPort
