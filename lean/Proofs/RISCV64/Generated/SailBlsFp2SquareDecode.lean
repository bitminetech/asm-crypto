import Proofs.RISCV64.Generated.SailBlsFp2SquareDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp2SquareDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFp2SquareDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp2SquareStarts : List Nat := blsfp2squareDecodeStarts0 ++ (blsfp2squareDecodeStarts1 ++ (blsfp2squareDecodeStarts2))

theorem blsfp2squareDecodeStartsComplete : some (List.range Crypto.BlsFp2Square.riscvInstructions.length) = some checkedBlsFp2SquareStarts := by
  decide +kernel

theorem blsfp2squareDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp2SquareStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp2Square.riscvInstructions) s off := by
  simp only [checkedBlsFp2SquareStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact blsfp2squareDecodePart0 s profile off h0
  · exact blsfp2squareDecodePart1 s profile off h1
  · exact blsfp2squareDecodePart2 s profile off h2

#print axioms blsfp2squareDecodeStartsComplete
#print axioms blsfp2squareDecodeAtStarts

end Crypto.RISCV64.SailPort
