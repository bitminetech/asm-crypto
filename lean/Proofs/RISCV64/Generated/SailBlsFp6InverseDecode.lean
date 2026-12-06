import Proofs.RISCV64.Generated.SailBlsFp6InverseDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp6InverseDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFp6InverseDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFp6InverseDecode.Part3
import Proofs.RISCV64.Generated.SailBlsFp6InverseDecode.Part4
import Proofs.RISCV64.Generated.SailBlsFp6InverseDecode.Part5
import Proofs.RISCV64.Generated.SailBlsFp6InverseDecode.Part6

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp6InverseStarts : List Nat := blsfp6inverseDecodeStarts0 ++ (blsfp6inverseDecodeStarts1 ++ (blsfp6inverseDecodeStarts2 ++ (blsfp6inverseDecodeStarts3 ++ (blsfp6inverseDecodeStarts4 ++ (blsfp6inverseDecodeStarts5 ++ (blsfp6inverseDecodeStarts6))))))

theorem blsfp6inverseDecodeStartsComplete : some (List.range Crypto.BlsFp6Inverse.riscvInstructions.length) = some checkedBlsFp6InverseStarts := by
  decide +kernel

theorem blsfp6inverseDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp6InverseStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6Inverse.riscvInstructions) s off := by
  simp only [checkedBlsFp6InverseStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · exact blsfp6inverseDecodePart0 s profile off h0
  · exact blsfp6inverseDecodePart1 s profile off h1
  · exact blsfp6inverseDecodePart2 s profile off h2
  · exact blsfp6inverseDecodePart3 s profile off h3
  · exact blsfp6inverseDecodePart4 s profile off h4
  · exact blsfp6inverseDecodePart5 s profile off h5
  · exact blsfp6inverseDecodePart6 s profile off h6

#print axioms blsfp6inverseDecodeStartsComplete
#print axioms blsfp6inverseDecodeAtStarts

end Crypto.RISCV64.SailPort
