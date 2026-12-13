import Proofs.RISCV64.Generated.SailBlsFp6MulVStandardDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp6MulVStandardDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFp6MulVStandardDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp6MulVStandardStarts : List Nat := blsfp6mulvstandardDecodeStarts0 ++ (blsfp6mulvstandardDecodeStarts1 ++ (blsfp6mulvstandardDecodeStarts2))

theorem blsfp6mulvstandardDecodeStartsComplete : some (List.range Crypto.BlsFp6MulVStandard.Image.riscvInstructions.length) = some checkedBlsFp6MulVStandardStarts := by
  decide +kernel

theorem blsfp6mulvstandardDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp6MulVStandardStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulVStandard.Image.riscvInstructions) s off := by
  simp only [checkedBlsFp6MulVStandardStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact blsfp6mulvstandardDecodePart0 s profile off h0
  · exact blsfp6mulvstandardDecodePart1 s profile off h1
  · exact blsfp6mulvstandardDecodePart2 s profile off h2

#print axioms blsfp6mulvstandardDecodeStartsComplete
#print axioms blsfp6mulvstandardDecodeAtStarts

end Crypto.RISCV64.SailPort
