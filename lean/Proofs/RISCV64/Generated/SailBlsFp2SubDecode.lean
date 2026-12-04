import Proofs.RISCV64.Generated.SailBlsFp2SubDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp2SubDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp2SubStarts : List Nat := blsfp2subDecodeStarts0 ++ (blsfp2subDecodeStarts1)

theorem blsfp2subDecodeStartsComplete : some (List.range Crypto.BlsFp2Sub.riscvInstructions.length) = some checkedBlsFp2SubStarts := by
  decide +kernel

theorem blsfp2subDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp2SubStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp2Sub.riscvInstructions) s off := by
  simp only [checkedBlsFp2SubStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact blsfp2subDecodePart0 s profile off h0
  · exact blsfp2subDecodePart1 s profile off h1

#print axioms blsfp2subDecodeStartsComplete
#print axioms blsfp2subDecodeAtStarts

end Crypto.RISCV64.SailPort
