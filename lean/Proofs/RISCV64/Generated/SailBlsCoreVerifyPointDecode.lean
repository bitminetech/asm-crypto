import Proofs.RISCV64.Generated.SailBlsCoreVerifyPointDecode.Part0
import Proofs.RISCV64.Generated.SailBlsCoreVerifyPointDecode.Part1
import Proofs.RISCV64.Generated.SailBlsCoreVerifyPointDecode.Part2
import Proofs.RISCV64.Generated.SailBlsCoreVerifyPointDecode.Part3
import Proofs.RISCV64.Generated.SailBlsCoreVerifyPointDecode.Part4

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsCoreVerifyPointStarts : List Nat := blscoreverifypointDecodeStarts0 ++ (blscoreverifypointDecodeStarts1 ++ (blscoreverifypointDecodeStarts2 ++ (blscoreverifypointDecodeStarts3 ++ (blscoreverifypointDecodeStarts4))))

theorem blscoreverifypointDecodeStartsComplete : some (List.range Crypto.BlsCoreVerifyPoint.Image.riscvInstructions.length) = some checkedBlsCoreVerifyPointStarts := by
  decide +kernel

theorem blscoreverifypointDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsCoreVerifyPointStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerifyPoint.Image.riscvInstructions) s off := by
  simp only [checkedBlsCoreVerifyPointStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4
  · exact blscoreverifypointDecodePart0 s profile off h0
  · exact blscoreverifypointDecodePart1 s profile off h1
  · exact blscoreverifypointDecodePart2 s profile off h2
  · exact blscoreverifypointDecodePart3 s profile off h3
  · exact blscoreverifypointDecodePart4 s profile off h4

#print axioms blscoreverifypointDecodeStartsComplete
#print axioms blscoreverifypointDecodeAtStarts

end Crypto.RISCV64.SailPort
