import Proofs.RISCV64.Generated.SailBlsXmdRunnerDecode.Part0
import Proofs.RISCV64.Generated.SailBlsXmdRunnerDecode.Part1
import Proofs.RISCV64.Generated.SailBlsXmdRunnerDecode.Part2
import Proofs.RISCV64.Generated.SailBlsXmdRunnerDecode.Part3
import Proofs.RISCV64.Generated.SailBlsXmdRunnerDecode.Part4
import Proofs.RISCV64.Generated.SailBlsXmdRunnerDecode.Part5
import Proofs.RISCV64.Generated.SailBlsXmdRunnerDecode.Part6
import Proofs.RISCV64.Generated.SailBlsXmdRunnerDecode.Part7
import Proofs.RISCV64.Generated.SailBlsXmdRunnerDecode.Part8
import Proofs.RISCV64.Generated.SailBlsXmdRunnerDecode.Part9

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsXmdRunnerStarts : List Nat := blsxmdrunnerDecodeStarts0 ++ (blsxmdrunnerDecodeStarts1 ++ (blsxmdrunnerDecodeStarts2 ++ (blsxmdrunnerDecodeStarts3 ++ (blsxmdrunnerDecodeStarts4 ++ (blsxmdrunnerDecodeStarts5 ++ (blsxmdrunnerDecodeStarts6 ++ (blsxmdrunnerDecodeStarts7 ++ (blsxmdrunnerDecodeStarts8 ++ (blsxmdrunnerDecodeStarts9)))))))))

theorem blsxmdrunnerDecodeStartsComplete : some (List.range Crypto.BlsXmd.RISCV64.runnerInstructions.length) = some checkedBlsXmdRunnerStarts := by
  decide +kernel

theorem blsxmdrunnerDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsXmdRunnerStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.runnerInstructions) s off := by
  simp only [checkedBlsXmdRunnerStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · exact blsxmdrunnerDecodePart0 s profile off h0
  · exact blsxmdrunnerDecodePart1 s profile off h1
  · exact blsxmdrunnerDecodePart2 s profile off h2
  · exact blsxmdrunnerDecodePart3 s profile off h3
  · exact blsxmdrunnerDecodePart4 s profile off h4
  · exact blsxmdrunnerDecodePart5 s profile off h5
  · exact blsxmdrunnerDecodePart6 s profile off h6
  · exact blsxmdrunnerDecodePart7 s profile off h7
  · exact blsxmdrunnerDecodePart8 s profile off h8
  · exact blsxmdrunnerDecodePart9 s profile off h9

#print axioms blsxmdrunnerDecodeStartsComplete
#print axioms blsxmdrunnerDecodeAtStarts

end Crypto.RISCV64.SailPort
