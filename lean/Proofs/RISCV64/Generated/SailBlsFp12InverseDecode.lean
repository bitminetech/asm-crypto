import Proofs.RISCV64.Generated.SailBlsFp12InverseDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp12InverseDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFp12InverseDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFp12InverseDecode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp12InverseStarts : List Nat := blsfp12inverseDecodeStarts0 ++ (blsfp12inverseDecodeStarts1 ++ (blsfp12inverseDecodeStarts2 ++ (blsfp12inverseDecodeStarts3)))

theorem blsfp12inverseDecodeStartsComplete : some (List.range Crypto.BlsFp12Inverse.riscvInstructions.length) = some checkedBlsFp12InverseStarts := by
  decide +kernel

theorem blsfp12inverseDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp12InverseStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12Inverse.riscvInstructions) s off := by
  simp only [checkedBlsFp12InverseStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact blsfp12inverseDecodePart0 s profile off h0
  · exact blsfp12inverseDecodePart1 s profile off h1
  · exact blsfp12inverseDecodePart2 s profile off h2
  · exact blsfp12inverseDecodePart3 s profile off h3

#print axioms blsfp12inverseDecodeStartsComplete
#print axioms blsfp12inverseDecodeAtStarts

end Crypto.RISCV64.SailPort
