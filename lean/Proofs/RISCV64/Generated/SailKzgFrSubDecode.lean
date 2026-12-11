import Proofs.RISCV64.Generated.SailKzgFrSubDecode.Part0
import Proofs.RISCV64.Generated.SailKzgFrSubDecode.Part1
import Proofs.RISCV64.Generated.SailKzgFrSubDecode.Part2
import Proofs.RISCV64.Generated.SailKzgFrSubDecode.Part3
import Proofs.RISCV64.Generated.SailKzgFrSubDecode.Part4
import Proofs.RISCV64.Generated.SailKzgFrSubDecode.Part5

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgFrSubStarts : List Nat := kzgfrsubDecodeStarts0 ++ (kzgfrsubDecodeStarts1 ++ (kzgfrsubDecodeStarts2 ++ (kzgfrsubDecodeStarts3 ++ (kzgfrsubDecodeStarts4 ++ (kzgfrsubDecodeStarts5)))))

theorem kzgfrsubDecodeStartsComplete : some (List.range Crypto.Kzg.FrSub.riscvInstructions.length) = some checkedKzgFrSubStarts := by
  decide +kernel

theorem kzgfrsubDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgFrSubStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrSub.riscvInstructions) s off := by
  simp only [checkedKzgFrSubStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5
  · exact kzgfrsubDecodePart0 s profile off h0
  · exact kzgfrsubDecodePart1 s profile off h1
  · exact kzgfrsubDecodePart2 s profile off h2
  · exact kzgfrsubDecodePart3 s profile off h3
  · exact kzgfrsubDecodePart4 s profile off h4
  · exact kzgfrsubDecodePart5 s profile off h5

#print axioms kzgfrsubDecodeStartsComplete
#print axioms kzgfrsubDecodeAtStarts

end Crypto.RISCV64.SailPort
