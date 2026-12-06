import Proofs.RISCV64.Generated.SailBlsFp2InverseDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp2InverseDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFp2InverseDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp2InverseStarts : List Nat := blsfp2inverseDecodeStarts0 ++ (blsfp2inverseDecodeStarts1 ++ (blsfp2inverseDecodeStarts2))

theorem blsfp2inverseDecodeStartsComplete : some (List.range Crypto.BlsFp2Inverse.riscvInstructions.length) = some checkedBlsFp2InverseStarts := by
  decide +kernel

theorem blsfp2inverseDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp2InverseStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp2Inverse.riscvInstructions) s off := by
  simp only [checkedBlsFp2InverseStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact blsfp2inverseDecodePart0 s profile off h0
  · exact blsfp2inverseDecodePart1 s profile off h1
  · exact blsfp2inverseDecodePart2 s profile off h2

#print axioms blsfp2inverseDecodeStartsComplete
#print axioms blsfp2inverseDecodeAtStarts

end Crypto.RISCV64.SailPort
