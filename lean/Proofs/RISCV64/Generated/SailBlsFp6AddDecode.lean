import Proofs.RISCV64.Generated.SailBlsFp6AddDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp6AddDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFp6AddDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp6AddStarts : List Nat := blsfp6addDecodeStarts0 ++ (blsfp6addDecodeStarts1 ++ (blsfp6addDecodeStarts2))

theorem blsfp6addDecodeStartsComplete : some (List.range Crypto.BlsFp6Add.riscvInstructions.length) = some checkedBlsFp6AddStarts := by
  decide +kernel

theorem blsfp6addDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp6AddStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6Add.riscvInstructions) s off := by
  simp only [checkedBlsFp6AddStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact blsfp6addDecodePart0 s profile off h0
  · exact blsfp6addDecodePart1 s profile off h1
  · exact blsfp6addDecodePart2 s profile off h2

#print axioms blsfp6addDecodeStartsComplete
#print axioms blsfp6addDecodeAtStarts

end Crypto.RISCV64.SailPort
