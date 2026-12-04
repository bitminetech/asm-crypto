import Proofs.RISCV64.Generated.SailBlsFpSubDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFpSubDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFpSubDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFpSubDecode.Part3
import Proofs.RISCV64.Generated.SailBlsFpSubDecode.Part4
import Proofs.RISCV64.Generated.SailBlsFpSubDecode.Part5
import Proofs.RISCV64.Generated.SailBlsFpSubDecode.Part6
import Proofs.RISCV64.Generated.SailBlsFpSubDecode.Part7

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFpSubStarts : List Nat := blsfpsubDecodeStarts0 ++ (blsfpsubDecodeStarts1 ++ (blsfpsubDecodeStarts2 ++ (blsfpsubDecodeStarts3 ++ (blsfpsubDecodeStarts4 ++ (blsfpsubDecodeStarts5 ++ (blsfpsubDecodeStarts6 ++ (blsfpsubDecodeStarts7)))))))

theorem blsfpsubDecodeStartsComplete : some (List.range Crypto.BlsFpSub.riscvInstructions.length) = some checkedBlsFpSubStarts := by
  decide +kernel

theorem blsfpsubDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFpSubStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpSub.riscvInstructions) s off := by
  simp only [checkedBlsFpSubStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact blsfpsubDecodePart0 s profile off h0
  · exact blsfpsubDecodePart1 s profile off h1
  · exact blsfpsubDecodePart2 s profile off h2
  · exact blsfpsubDecodePart3 s profile off h3
  · exact blsfpsubDecodePart4 s profile off h4
  · exact blsfpsubDecodePart5 s profile off h5
  · exact blsfpsubDecodePart6 s profile off h6
  · exact blsfpsubDecodePart7 s profile off h7

#print axioms blsfpsubDecodeStartsComplete
#print axioms blsfpsubDecodeAtStarts

end Crypto.RISCV64.SailPort
