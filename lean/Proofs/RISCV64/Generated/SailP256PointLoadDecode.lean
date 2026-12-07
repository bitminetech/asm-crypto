import Proofs.RISCV64.Generated.SailP256PointLoadDecode.Part0
import Proofs.RISCV64.Generated.SailP256PointLoadDecode.Part1
import Proofs.RISCV64.Generated.SailP256PointLoadDecode.Part2
import Proofs.RISCV64.Generated.SailP256PointLoadDecode.Part3
import Proofs.RISCV64.Generated.SailP256PointLoadDecode.Part4

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedP256PointLoadStarts : List Nat := p256pointloadDecodeStarts0 ++ (p256pointloadDecodeStarts1 ++ (p256pointloadDecodeStarts2 ++ (p256pointloadDecodeStarts3 ++ (p256pointloadDecodeStarts4))))

theorem p256pointloadDecodeStartsComplete : some (List.range Crypto.P256.PointLoadImage.RISCV64.instructions.length) = some checkedP256PointLoadStarts := by
  decide +kernel

theorem p256pointloadDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedP256PointLoadStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointLoadImage.RISCV64.instructions) s off := by
  simp only [checkedP256PointLoadStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4
  · exact p256pointloadDecodePart0 s profile off h0
  · exact p256pointloadDecodePart1 s profile off h1
  · exact p256pointloadDecodePart2 s profile off h2
  · exact p256pointloadDecodePart3 s profile off h3
  · exact p256pointloadDecodePart4 s profile off h4

#print axioms p256pointloadDecodeStartsComplete
#print axioms p256pointloadDecodeAtStarts

end Crypto.RISCV64.SailPort
