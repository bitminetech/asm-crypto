import Proofs.RISCV64.Generated.SailKzgFrFromBytesDecode.Part0
import Proofs.RISCV64.Generated.SailKzgFrFromBytesDecode.Part1
import Proofs.RISCV64.Generated.SailKzgFrFromBytesDecode.Part2
import Proofs.RISCV64.Generated.SailKzgFrFromBytesDecode.Part3
import Proofs.RISCV64.Generated.SailKzgFrFromBytesDecode.Part4
import Proofs.RISCV64.Generated.SailKzgFrFromBytesDecode.Part5
import Proofs.RISCV64.Generated.SailKzgFrFromBytesDecode.Part6
import Proofs.RISCV64.Generated.SailKzgFrFromBytesDecode.Part7
import Proofs.RISCV64.Generated.SailKzgFrFromBytesDecode.Part8
import Proofs.RISCV64.Generated.SailKzgFrFromBytesDecode.Part9
import Proofs.RISCV64.Generated.SailKzgFrFromBytesDecode.Part10

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgFrFromBytesStarts : List Nat := kzgfrfrombytesDecodeStarts0 ++ (kzgfrfrombytesDecodeStarts1 ++ (kzgfrfrombytesDecodeStarts2 ++ (kzgfrfrombytesDecodeStarts3 ++ (kzgfrfrombytesDecodeStarts4 ++ (kzgfrfrombytesDecodeStarts5 ++ (kzgfrfrombytesDecodeStarts6 ++ (kzgfrfrombytesDecodeStarts7 ++ (kzgfrfrombytesDecodeStarts8 ++ (kzgfrfrombytesDecodeStarts9 ++ (kzgfrfrombytesDecodeStarts10))))))))))

theorem kzgfrfrombytesDecodeStartsComplete : some (List.range Crypto.Kzg.FrFromBytes.riscvInstructions.length) = some checkedKzgFrFromBytesStarts := by
  decide +kernel

theorem kzgfrfrombytesDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgFrFromBytesStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromBytes.riscvInstructions) s off := by
  simp only [checkedKzgFrFromBytesStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
  · exact kzgfrfrombytesDecodePart0 s profile off h0
  · exact kzgfrfrombytesDecodePart1 s profile off h1
  · exact kzgfrfrombytesDecodePart2 s profile off h2
  · exact kzgfrfrombytesDecodePart3 s profile off h3
  · exact kzgfrfrombytesDecodePart4 s profile off h4
  · exact kzgfrfrombytesDecodePart5 s profile off h5
  · exact kzgfrfrombytesDecodePart6 s profile off h6
  · exact kzgfrfrombytesDecodePart7 s profile off h7
  · exact kzgfrfrombytesDecodePart8 s profile off h8
  · exact kzgfrfrombytesDecodePart9 s profile off h9
  · exact kzgfrfrombytesDecodePart10 s profile off h10

#print axioms kzgfrfrombytesDecodeStartsComplete
#print axioms kzgfrfrombytesDecodeAtStarts

end Crypto.RISCV64.SailPort
