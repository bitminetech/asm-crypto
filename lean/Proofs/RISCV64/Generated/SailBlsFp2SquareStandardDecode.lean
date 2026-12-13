import Proofs.RISCV64.Generated.SailBlsFp2SquareStandardDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp2SquareStandardDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFp2SquareStandardDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp2SquareStandardStarts : List Nat := blsfp2squarestandardDecodeStarts0 ++ (blsfp2squarestandardDecodeStarts1 ++ (blsfp2squarestandardDecodeStarts2))

theorem blsfp2squarestandardDecodeStartsComplete : some (List.range Crypto.BlsFp2SquareStandard.Image.riscvInstructions.length) = some checkedBlsFp2SquareStandardStarts := by
  decide +kernel

theorem blsfp2squarestandardDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp2SquareStandardStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp2SquareStandard.Image.riscvInstructions) s off := by
  simp only [checkedBlsFp2SquareStandardStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact blsfp2squarestandardDecodePart0 s profile off h0
  · exact blsfp2squarestandardDecodePart1 s profile off h1
  · exact blsfp2squarestandardDecodePart2 s profile off h2

#print axioms blsfp2squarestandardDecodeStartsComplete
#print axioms blsfp2squarestandardDecodeAtStarts

end Crypto.RISCV64.SailPort
