import Proofs.RISCV64.Generated.SailP256PointDoubleDecode.Part0
import Proofs.RISCV64.Generated.SailP256PointDoubleDecode.Part1
import Proofs.RISCV64.Generated.SailP256PointDoubleDecode.Part2
import Proofs.RISCV64.Generated.SailP256PointDoubleDecode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedP256PointDoubleStarts : List Nat := p256pointdoubleDecodeStarts0 ++ (p256pointdoubleDecodeStarts1 ++ (p256pointdoubleDecodeStarts2 ++ (p256pointdoubleDecodeStarts3)))

theorem p256pointdoubleDecodeStartsComplete : some (List.range Crypto.P256.PointDoubleImage.RISCV64.instructions.length) = some checkedP256PointDoubleStarts := by
  decide +kernel

theorem p256pointdoubleDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedP256PointDoubleStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointDoubleImage.RISCV64.instructions) s off := by
  simp only [checkedP256PointDoubleStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact p256pointdoubleDecodePart0 s profile off h0
  · exact p256pointdoubleDecodePart1 s profile off h1
  · exact p256pointdoubleDecodePart2 s profile off h2
  · exact p256pointdoubleDecodePart3 s profile off h3

#print axioms p256pointdoubleDecodeStartsComplete
#print axioms p256pointdoubleDecodeAtStarts

end Crypto.RISCV64.SailPort
