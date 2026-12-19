import Proofs.RISCV64.Generated.SailBlsCoreVerifyDecode.Part0
import Proofs.RISCV64.Generated.SailBlsCoreVerifyDecode.Part1
import Proofs.RISCV64.Generated.SailBlsCoreVerifyDecode.Part2
import Proofs.RISCV64.Generated.SailBlsCoreVerifyDecode.Part3
import Proofs.RISCV64.Generated.SailBlsCoreVerifyDecode.Part4

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsCoreVerifyStarts : List Nat := blscoreverifyDecodeStarts0 ++ (blscoreverifyDecodeStarts1 ++ (blscoreverifyDecodeStarts2 ++ (blscoreverifyDecodeStarts3 ++ (blscoreverifyDecodeStarts4))))

theorem blscoreverifyDecodeStartsComplete : some (List.range Crypto.BlsCoreVerify.Image.riscvInstructions.length) = some checkedBlsCoreVerifyStarts := by
  decide +kernel

theorem blscoreverifyDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsCoreVerifyStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsCoreVerify.Image.riscvInstructions) s off := by
  simp only [checkedBlsCoreVerifyStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4
  · exact blscoreverifyDecodePart0 s profile off h0
  · exact blscoreverifyDecodePart1 s profile off h1
  · exact blscoreverifyDecodePart2 s profile off h2
  · exact blscoreverifyDecodePart3 s profile off h3
  · exact blscoreverifyDecodePart4 s profile off h4

#print axioms blscoreverifyDecodeStartsComplete
#print axioms blscoreverifyDecodeAtStarts

end Crypto.RISCV64.SailPort
