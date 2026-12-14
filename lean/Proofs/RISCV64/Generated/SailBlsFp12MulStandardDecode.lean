import Proofs.RISCV64.Generated.SailBlsFp12MulStandardDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp12MulStandardDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFp12MulStandardDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFp12MulStandardDecode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp12MulStandardStarts : List Nat := blsfp12mulstandardDecodeStarts0 ++ (blsfp12mulstandardDecodeStarts1 ++ (blsfp12mulstandardDecodeStarts2 ++ (blsfp12mulstandardDecodeStarts3)))

theorem blsfp12mulstandardDecodeStartsComplete : some (List.range Crypto.BlsFp12MulStandard.riscvInstructions.length) = some checkedBlsFp12MulStandardStarts := by
  decide +kernel

theorem blsfp12mulstandardDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp12MulStandardStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulStandard.riscvInstructions) s off := by
  simp only [checkedBlsFp12MulStandardStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact blsfp12mulstandardDecodePart0 s profile off h0
  · exact blsfp12mulstandardDecodePart1 s profile off h1
  · exact blsfp12mulstandardDecodePart2 s profile off h2
  · exact blsfp12mulstandardDecodePart3 s profile off h3

#print axioms blsfp12mulstandardDecodeStartsComplete
#print axioms blsfp12mulstandardDecodeAtStarts

end Crypto.RISCV64.SailPort
