import Proofs.RISCV64.Generated.SailBlsFp2MulDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp2MulDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFp2MulDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFp2MulDecode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp2MulStarts : List Nat := blsfp2mulDecodeStarts0 ++ (blsfp2mulDecodeStarts1 ++ (blsfp2mulDecodeStarts2 ++ (blsfp2mulDecodeStarts3)))

theorem blsfp2mulDecodeStartsComplete : some (List.range Crypto.BlsFp2Mul.riscvInstructions.length) = some checkedBlsFp2MulStarts := by
  decide +kernel

theorem blsfp2mulDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp2MulStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp2Mul.riscvInstructions) s off := by
  simp only [checkedBlsFp2MulStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact blsfp2mulDecodePart0 s profile off h0
  · exact blsfp2mulDecodePart1 s profile off h1
  · exact blsfp2mulDecodePart2 s profile off h2
  · exact blsfp2mulDecodePart3 s profile off h3

#print axioms blsfp2mulDecodeStartsComplete
#print axioms blsfp2mulDecodeAtStarts

end Crypto.RISCV64.SailPort
