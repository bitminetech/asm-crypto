import Proofs.RISCV64.Generated.SailBlsFp2Sgn0Decode.Part0
import Proofs.RISCV64.Generated.SailBlsFp2Sgn0Decode.Part1
import Proofs.RISCV64.Generated.SailBlsFp2Sgn0Decode.Part2
import Proofs.RISCV64.Generated.SailBlsFp2Sgn0Decode.Part3
import Proofs.RISCV64.Generated.SailBlsFp2Sgn0Decode.Part4

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp2Sgn0Starts : List Nat := blsfp2sgn0DecodeStarts0 ++ (blsfp2sgn0DecodeStarts1 ++ (blsfp2sgn0DecodeStarts2 ++ (blsfp2sgn0DecodeStarts3 ++ (blsfp2sgn0DecodeStarts4))))

theorem blsfp2sgn0DecodeStartsComplete : some (List.range Crypto.BlsFp2Sgn0.riscvInstructions.length) = some checkedBlsFp2Sgn0Starts := by
  decide +kernel

theorem blsfp2sgn0DecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp2Sgn0Starts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp2Sgn0.riscvInstructions) s off := by
  simp only [checkedBlsFp2Sgn0Starts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4
  · exact blsfp2sgn0DecodePart0 s profile off h0
  · exact blsfp2sgn0DecodePart1 s profile off h1
  · exact blsfp2sgn0DecodePart2 s profile off h2
  · exact blsfp2sgn0DecodePart3 s profile off h3
  · exact blsfp2sgn0DecodePart4 s profile off h4

#print axioms blsfp2sgn0DecodeStartsComplete
#print axioms blsfp2sgn0DecodeAtStarts

end Crypto.RISCV64.SailPort
