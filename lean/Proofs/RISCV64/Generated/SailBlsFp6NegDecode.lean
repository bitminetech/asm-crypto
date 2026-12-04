import Proofs.RISCV64.Generated.SailBlsFp6NegDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp6NegDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp6NegStarts : List Nat := blsfp6negDecodeStarts0 ++ (blsfp6negDecodeStarts1)

theorem blsfp6negDecodeStartsComplete : some (List.range Crypto.BlsFp6Neg.riscvInstructions.length) = some checkedBlsFp6NegStarts := by
  decide +kernel

theorem blsfp6negDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp6NegStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6Neg.riscvInstructions) s off := by
  simp only [checkedBlsFp6NegStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact blsfp6negDecodePart0 s profile off h0
  · exact blsfp6negDecodePart1 s profile off h1

#print axioms blsfp6negDecodeStartsComplete
#print axioms blsfp6negDecodeAtStarts

end Crypto.RISCV64.SailPort
