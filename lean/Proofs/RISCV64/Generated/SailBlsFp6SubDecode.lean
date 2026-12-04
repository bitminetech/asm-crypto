import Proofs.RISCV64.Generated.SailBlsFp6SubDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp6SubDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFp6SubDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp6SubStarts : List Nat := blsfp6subDecodeStarts0 ++ (blsfp6subDecodeStarts1 ++ (blsfp6subDecodeStarts2))

theorem blsfp6subDecodeStartsComplete : some (List.range Crypto.BlsFp6Sub.riscvInstructions.length) = some checkedBlsFp6SubStarts := by
  decide +kernel

theorem blsfp6subDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp6SubStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6Sub.riscvInstructions) s off := by
  simp only [checkedBlsFp6SubStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact blsfp6subDecodePart0 s profile off h0
  · exact blsfp6subDecodePart1 s profile off h1
  · exact blsfp6subDecodePart2 s profile off h2

#print axioms blsfp6subDecodeStartsComplete
#print axioms blsfp6subDecodeAtStarts

end Crypto.RISCV64.SailPort
