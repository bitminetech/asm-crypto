import Proofs.RISCV64.Generated.SailBlsFp2NegDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp2NegDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp2NegStarts : List Nat := blsfp2negDecodeStarts0 ++ (blsfp2negDecodeStarts1)

theorem blsfp2negDecodeStartsComplete : some (List.range Crypto.BlsFp2Neg.riscvInstructions.length) = some checkedBlsFp2NegStarts := by
  decide +kernel

theorem blsfp2negDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp2NegStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp2Neg.riscvInstructions) s off := by
  simp only [checkedBlsFp2NegStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact blsfp2negDecodePart0 s profile off h0
  · exact blsfp2negDecodePart1 s profile off h1

#print axioms blsfp2negDecodeStartsComplete
#print axioms blsfp2negDecodeAtStarts

end Crypto.RISCV64.SailPort
