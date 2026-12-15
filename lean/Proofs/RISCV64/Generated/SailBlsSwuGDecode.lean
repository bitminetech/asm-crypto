import Proofs.RISCV64.Generated.SailBlsSwuGDecode.Part0
import Proofs.RISCV64.Generated.SailBlsSwuGDecode.Part1
import Proofs.RISCV64.Generated.SailBlsSwuGDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsSwuGStarts : List Nat := blsswugDecodeStarts0 ++ (blsswugDecodeStarts1 ++ (blsswugDecodeStarts2))

theorem blsswugDecodeStartsComplete : some (List.range Crypto.BlsSwuG.riscvInstructions.length) = some checkedBlsSwuGStarts := by
  decide +kernel

theorem blsswugDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsSwuGStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsSwuG.riscvInstructions) s off := by
  simp only [checkedBlsSwuGStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact blsswugDecodePart0 s profile off h0
  · exact blsswugDecodePart1 s profile off h1
  · exact blsswugDecodePart2 s profile off h2

#print axioms blsswugDecodeStartsComplete
#print axioms blsswugDecodeAtStarts

end Crypto.RISCV64.SailPort
