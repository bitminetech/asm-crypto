import Proofs.RISCV64.Generated.SailBlsFpSubStandardDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFpSubStandardDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFpSubStandardDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFpSubStandardDecode.Part3
import Proofs.RISCV64.Generated.SailBlsFpSubStandardDecode.Part4
import Proofs.RISCV64.Generated.SailBlsFpSubStandardDecode.Part5

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFpSubStandardStarts : List Nat := blsfpsubstandardDecodeStarts0 ++ (blsfpsubstandardDecodeStarts1 ++ (blsfpsubstandardDecodeStarts2 ++ (blsfpsubstandardDecodeStarts3 ++ (blsfpsubstandardDecodeStarts4 ++ (blsfpsubstandardDecodeStarts5)))))

theorem blsfpsubstandardDecodeStartsComplete : some (List.range Crypto.BlsFpSub.StandardImage.riscvInstructions.length) = some checkedBlsFpSubStandardStarts := by
  decide +kernel

theorem blsfpsubstandardDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFpSubStandardStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpSub.StandardImage.riscvInstructions) s off := by
  simp only [checkedBlsFpSubStandardStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5
  · exact blsfpsubstandardDecodePart0 s profile off h0
  · exact blsfpsubstandardDecodePart1 s profile off h1
  · exact blsfpsubstandardDecodePart2 s profile off h2
  · exact blsfpsubstandardDecodePart3 s profile off h3
  · exact blsfpsubstandardDecodePart4 s profile off h4
  · exact blsfpsubstandardDecodePart5 s profile off h5

#print axioms blsfpsubstandardDecodeStartsComplete
#print axioms blsfpsubstandardDecodeAtStarts

end Crypto.RISCV64.SailPort
