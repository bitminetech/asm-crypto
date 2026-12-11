import Proofs.RISCV64.Generated.SailBlsFp6NegStandardDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp6NegStandardDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp6NegStandardStarts : List Nat := blsfp6negstandardDecodeStarts0 ++ (blsfp6negstandardDecodeStarts1)

theorem blsfp6negstandardDecodeStartsComplete : some (List.range Crypto.BlsFp6NegStandard.riscvInstructions.length) = some checkedBlsFp6NegStandardStarts := by
  decide +kernel

theorem blsfp6negstandardDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp6NegStandardStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6NegStandard.riscvInstructions) s off := by
  simp only [checkedBlsFp6NegStandardStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact blsfp6negstandardDecodePart0 s profile off h0
  · exact blsfp6negstandardDecodePart1 s profile off h1

#print axioms blsfp6negstandardDecodeStartsComplete
#print axioms blsfp6negstandardDecodeAtStarts

end Crypto.RISCV64.SailPort
