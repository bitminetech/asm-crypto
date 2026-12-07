import Proofs.RISCV64.Generated.SailP256PointAddDecode.Part0
import Proofs.RISCV64.Generated.SailP256PointAddDecode.Part1
import Proofs.RISCV64.Generated.SailP256PointAddDecode.Part2
import Proofs.RISCV64.Generated.SailP256PointAddDecode.Part3
import Proofs.RISCV64.Generated.SailP256PointAddDecode.Part4

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedP256PointAddStarts : List Nat := p256pointaddDecodeStarts0 ++ (p256pointaddDecodeStarts1 ++ (p256pointaddDecodeStarts2 ++ (p256pointaddDecodeStarts3 ++ (p256pointaddDecodeStarts4))))

theorem p256pointaddDecodeStartsComplete : some (List.range Crypto.P256.PointAddImage.RISCV64.instructions.length) = some checkedP256PointAddStarts := by
  decide +kernel

theorem p256pointaddDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedP256PointAddStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAddImage.RISCV64.instructions) s off := by
  simp only [checkedP256PointAddStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4
  · exact p256pointaddDecodePart0 s profile off h0
  · exact p256pointaddDecodePart1 s profile off h1
  · exact p256pointaddDecodePart2 s profile off h2
  · exact p256pointaddDecodePart3 s profile off h3
  · exact p256pointaddDecodePart4 s profile off h4

#print axioms p256pointaddDecodeStartsComplete
#print axioms p256pointaddDecodeAtStarts

end Crypto.RISCV64.SailPort
