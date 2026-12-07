import Proofs.RISCV64.Generated.SailBlsPsi2Decode.Part0
import Proofs.RISCV64.Generated.SailBlsPsi2Decode.Part1
import Proofs.RISCV64.Generated.SailBlsPsi2Decode.Part2
import Proofs.RISCV64.Generated.SailBlsPsi2Decode.Part3
import Proofs.RISCV64.Generated.SailBlsPsi2Decode.Part4
import Proofs.RISCV64.Generated.SailBlsPsi2Decode.Part5

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsPsi2Starts : List Nat := blspsi2DecodeStarts0 ++ (blspsi2DecodeStarts1 ++ (blspsi2DecodeStarts2 ++ (blspsi2DecodeStarts3 ++ (blspsi2DecodeStarts4 ++ (blspsi2DecodeStarts5)))))

theorem blspsi2DecodeStartsComplete : some (List.range Crypto.BlsPsi2.riscvInstructions.length) = some checkedBlsPsi2Starts := by
  decide +kernel

theorem blspsi2DecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsPsi2Starts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsPsi2.riscvInstructions) s off := by
  simp only [checkedBlsPsi2Starts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5
  · exact blspsi2DecodePart0 s profile off h0
  · exact blspsi2DecodePart1 s profile off h1
  · exact blspsi2DecodePart2 s profile off h2
  · exact blspsi2DecodePart3 s profile off h3
  · exact blspsi2DecodePart4 s profile off h4
  · exact blspsi2DecodePart5 s profile off h5

#print axioms blspsi2DecodeStartsComplete
#print axioms blspsi2DecodeAtStarts

end Crypto.RISCV64.SailPort
