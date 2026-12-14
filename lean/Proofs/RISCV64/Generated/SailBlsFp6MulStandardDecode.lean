import Proofs.RISCV64.Generated.SailBlsFp6MulStandardDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp6MulStandardDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFp6MulStandardDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFp6MulStandardDecode.Part3
import Proofs.RISCV64.Generated.SailBlsFp6MulStandardDecode.Part4
import Proofs.RISCV64.Generated.SailBlsFp6MulStandardDecode.Part5
import Proofs.RISCV64.Generated.SailBlsFp6MulStandardDecode.Part6

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp6MulStandardStarts : List Nat := blsfp6mulstandardDecodeStarts0 ++ (blsfp6mulstandardDecodeStarts1 ++ (blsfp6mulstandardDecodeStarts2 ++ (blsfp6mulstandardDecodeStarts3 ++ (blsfp6mulstandardDecodeStarts4 ++ (blsfp6mulstandardDecodeStarts5 ++ (blsfp6mulstandardDecodeStarts6))))))

theorem blsfp6mulstandardDecodeStartsComplete : some (List.range Crypto.BlsFp6MulStandard.riscvInstructions.length) = some checkedBlsFp6MulStandardStarts := by
  decide +kernel

theorem blsfp6mulstandardDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp6MulStandardStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulStandard.riscvInstructions) s off := by
  simp only [checkedBlsFp6MulStandardStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · exact blsfp6mulstandardDecodePart0 s profile off h0
  · exact blsfp6mulstandardDecodePart1 s profile off h1
  · exact blsfp6mulstandardDecodePart2 s profile off h2
  · exact blsfp6mulstandardDecodePart3 s profile off h3
  · exact blsfp6mulstandardDecodePart4 s profile off h4
  · exact blsfp6mulstandardDecodePart5 s profile off h5
  · exact blsfp6mulstandardDecodePart6 s profile off h6

#print axioms blsfp6mulstandardDecodeStartsComplete
#print axioms blsfp6mulstandardDecodeAtStarts

end Crypto.RISCV64.SailPort
