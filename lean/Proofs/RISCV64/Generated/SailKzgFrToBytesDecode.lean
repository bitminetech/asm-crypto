import Proofs.RISCV64.Generated.SailKzgFrToBytesDecode.Part0
import Proofs.RISCV64.Generated.SailKzgFrToBytesDecode.Part1
import Proofs.RISCV64.Generated.SailKzgFrToBytesDecode.Part2
import Proofs.RISCV64.Generated.SailKzgFrToBytesDecode.Part3
import Proofs.RISCV64.Generated.SailKzgFrToBytesDecode.Part4
import Proofs.RISCV64.Generated.SailKzgFrToBytesDecode.Part5
import Proofs.RISCV64.Generated.SailKzgFrToBytesDecode.Part6

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgFrToBytesStarts : List Nat := kzgfrtobytesDecodeStarts0 ++ (kzgfrtobytesDecodeStarts1 ++ (kzgfrtobytesDecodeStarts2 ++ (kzgfrtobytesDecodeStarts3 ++ (kzgfrtobytesDecodeStarts4 ++ (kzgfrtobytesDecodeStarts5 ++ (kzgfrtobytesDecodeStarts6))))))

theorem kzgfrtobytesDecodeStartsComplete : some (List.range Crypto.Kzg.FrToBytes.riscvInstructions.length) = some checkedKzgFrToBytesStarts := by
  decide +kernel

theorem kzgfrtobytesDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgFrToBytesStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrToBytes.riscvInstructions) s off := by
  simp only [checkedKzgFrToBytesStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · exact kzgfrtobytesDecodePart0 s profile off h0
  · exact kzgfrtobytesDecodePart1 s profile off h1
  · exact kzgfrtobytesDecodePart2 s profile off h2
  · exact kzgfrtobytesDecodePart3 s profile off h3
  · exact kzgfrtobytesDecodePart4 s profile off h4
  · exact kzgfrtobytesDecodePart5 s profile off h5
  · exact kzgfrtobytesDecodePart6 s profile off h6

#print axioms kzgfrtobytesDecodeStartsComplete
#print axioms kzgfrtobytesDecodeAtStarts

end Crypto.RISCV64.SailPort
