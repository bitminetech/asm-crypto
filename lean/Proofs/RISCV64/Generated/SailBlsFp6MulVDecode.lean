import Proofs.RISCV64.Generated.SailBlsFp6MulVDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp6MulVDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFp6MulVDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFp6MulVDecode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp6MulVStarts : List Nat := blsfp6mulvDecodeStarts0 ++ (blsfp6mulvDecodeStarts1 ++ (blsfp6mulvDecodeStarts2 ++ (blsfp6mulvDecodeStarts3)))

theorem blsfp6mulvDecodeStartsComplete : some (List.range Crypto.BlsFp6MulV.riscvInstructions.length) = some checkedBlsFp6MulVStarts := by
  decide +kernel

theorem blsfp6mulvDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp6MulVStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6MulV.riscvInstructions) s off := by
  simp only [checkedBlsFp6MulVStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact blsfp6mulvDecodePart0 s profile off h0
  · exact blsfp6mulvDecodePart1 s profile off h1
  · exact blsfp6mulvDecodePart2 s profile off h2
  · exact blsfp6mulvDecodePart3 s profile off h3

#print axioms blsfp6mulvDecodeStartsComplete
#print axioms blsfp6mulvDecodeAtStarts

end Crypto.RISCV64.SailPort
