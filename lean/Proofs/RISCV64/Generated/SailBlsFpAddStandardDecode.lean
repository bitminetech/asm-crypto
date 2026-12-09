import Proofs.RISCV64.Generated.SailBlsFpAddStandardDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFpAddStandardDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFpAddStandardDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFpAddStandardDecode.Part3
import Proofs.RISCV64.Generated.SailBlsFpAddStandardDecode.Part4
import Proofs.RISCV64.Generated.SailBlsFpAddStandardDecode.Part5
import Proofs.RISCV64.Generated.SailBlsFpAddStandardDecode.Part6

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFpAddStandardStarts : List Nat := blsfpaddstandardDecodeStarts0 ++ (blsfpaddstandardDecodeStarts1 ++ (blsfpaddstandardDecodeStarts2 ++ (blsfpaddstandardDecodeStarts3 ++ (blsfpaddstandardDecodeStarts4 ++ (blsfpaddstandardDecodeStarts5 ++ (blsfpaddstandardDecodeStarts6))))))

theorem blsfpaddstandardDecodeStartsComplete : some (List.range Crypto.BlsFpAdd.StandardImage.riscvInstructions.length) = some checkedBlsFpAddStandardStarts := by
  decide +kernel

theorem blsfpaddstandardDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFpAddStandardStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpAdd.StandardImage.riscvInstructions) s off := by
  simp only [checkedBlsFpAddStandardStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · exact blsfpaddstandardDecodePart0 s profile off h0
  · exact blsfpaddstandardDecodePart1 s profile off h1
  · exact blsfpaddstandardDecodePart2 s profile off h2
  · exact blsfpaddstandardDecodePart3 s profile off h3
  · exact blsfpaddstandardDecodePart4 s profile off h4
  · exact blsfpaddstandardDecodePart5 s profile off h5
  · exact blsfpaddstandardDecodePart6 s profile off h6

#print axioms blsfpaddstandardDecodeStartsComplete
#print axioms blsfpaddstandardDecodeAtStarts

end Crypto.RISCV64.SailPort
