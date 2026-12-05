import Proofs.RISCV64.Generated.SailBlsFp12SquareDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp12SquareDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFp12SquareDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFp12SquareDecode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp12SquareStarts : List Nat := blsfp12squareDecodeStarts0 ++ (blsfp12squareDecodeStarts1 ++ (blsfp12squareDecodeStarts2 ++ (blsfp12squareDecodeStarts3)))

theorem blsfp12squareDecodeStartsComplete : some (List.range Crypto.BlsFp12Square.riscvInstructions.length) = some checkedBlsFp12SquareStarts := by
  decide +kernel

theorem blsfp12squareDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp12SquareStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12Square.riscvInstructions) s off := by
  simp only [checkedBlsFp12SquareStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact blsfp12squareDecodePart0 s profile off h0
  · exact blsfp12squareDecodePart1 s profile off h1
  · exact blsfp12squareDecodePart2 s profile off h2
  · exact blsfp12squareDecodePart3 s profile off h3

#print axioms blsfp12squareDecodeStartsComplete
#print axioms blsfp12squareDecodeAtStarts

end Crypto.RISCV64.SailPort
