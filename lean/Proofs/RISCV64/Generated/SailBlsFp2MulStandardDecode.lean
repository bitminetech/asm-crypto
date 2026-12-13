import Proofs.RISCV64.Generated.SailBlsFp2MulStandardDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp2MulStandardDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFp2MulStandardDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp2MulStandardStarts : List Nat := blsfp2mulstandardDecodeStarts0 ++ (blsfp2mulstandardDecodeStarts1 ++ (blsfp2mulstandardDecodeStarts2))

theorem blsfp2mulstandardDecodeStartsComplete : some (List.range Crypto.BlsFp2MulStandard.Image.riscvInstructions.length) = some checkedBlsFp2MulStandardStarts := by
  decide +kernel

theorem blsfp2mulstandardDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp2MulStandardStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp2MulStandard.Image.riscvInstructions) s off := by
  simp only [checkedBlsFp2MulStandardStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact blsfp2mulstandardDecodePart0 s profile off h0
  · exact blsfp2mulstandardDecodePart1 s profile off h1
  · exact blsfp2mulstandardDecodePart2 s profile off h2

#print axioms blsfp2mulstandardDecodeStartsComplete
#print axioms blsfp2mulstandardDecodeAtStarts

end Crypto.RISCV64.SailPort
