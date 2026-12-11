import Proofs.RISCV64.Generated.SailBlsFp2NegStandardDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp2NegStandardDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp2NegStandardStarts : List Nat := blsfp2negstandardDecodeStarts0 ++ (blsfp2negstandardDecodeStarts1)

theorem blsfp2negstandardDecodeStartsComplete : some (List.range Crypto.BlsFp2NegStandard.riscvInstructions.length) = some checkedBlsFp2NegStandardStarts := by
  decide +kernel

theorem blsfp2negstandardDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp2NegStandardStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp2NegStandard.riscvInstructions) s off := by
  simp only [checkedBlsFp2NegStandardStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact blsfp2negstandardDecodePart0 s profile off h0
  · exact blsfp2negstandardDecodePart1 s profile off h1

#print axioms blsfp2negstandardDecodeStartsComplete
#print axioms blsfp2negstandardDecodeAtStarts

end Crypto.RISCV64.SailPort
