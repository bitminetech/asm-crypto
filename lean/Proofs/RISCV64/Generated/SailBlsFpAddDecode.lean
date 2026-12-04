import Proofs.RISCV64.Generated.SailBlsFpAddDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFpAddDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFpAddDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFpAddDecode.Part3
import Proofs.RISCV64.Generated.SailBlsFpAddDecode.Part4
import Proofs.RISCV64.Generated.SailBlsFpAddDecode.Part5
import Proofs.RISCV64.Generated.SailBlsFpAddDecode.Part6

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFpAddStarts : List Nat := blsfpaddDecodeStarts0 ++ (blsfpaddDecodeStarts1 ++ (blsfpaddDecodeStarts2 ++ (blsfpaddDecodeStarts3 ++ (blsfpaddDecodeStarts4 ++ (blsfpaddDecodeStarts5 ++ (blsfpaddDecodeStarts6))))))

theorem blsfpaddDecodeStartsComplete : some (List.range Crypto.BlsFpAdd.riscvInstructions.length) = some checkedBlsFpAddStarts := by
  decide +kernel

theorem blsfpaddDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFpAddStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpAdd.riscvInstructions) s off := by
  simp only [checkedBlsFpAddStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · exact blsfpaddDecodePart0 s profile off h0
  · exact blsfpaddDecodePart1 s profile off h1
  · exact blsfpaddDecodePart2 s profile off h2
  · exact blsfpaddDecodePart3 s profile off h3
  · exact blsfpaddDecodePart4 s profile off h4
  · exact blsfpaddDecodePart5 s profile off h5
  · exact blsfpaddDecodePart6 s profile off h6

#print axioms blsfpaddDecodeStartsComplete
#print axioms blsfpaddDecodeAtStarts

end Crypto.RISCV64.SailPort
