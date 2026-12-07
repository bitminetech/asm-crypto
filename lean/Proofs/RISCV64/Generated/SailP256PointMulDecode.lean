import Proofs.RISCV64.Generated.SailP256PointMulDecode.Part0
import Proofs.RISCV64.Generated.SailP256PointMulDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedP256PointMulStarts : List Nat := p256pointmulDecodeStarts0 ++ (p256pointmulDecodeStarts1)

theorem p256pointmulDecodeStartsComplete : some (List.range Crypto.P256.PointMulImage.RISCV64.instructions.length) = some checkedP256PointMulStarts := by
  decide +kernel

theorem p256pointmulDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedP256PointMulStarts) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PointMul.RISCV64.decodeChunk Crypto.P256.PointMulImage.RISCV64.instructions) s off := by
  simp only [checkedP256PointMulStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact p256pointmulDecodePart0 s profile off h0
  · exact p256pointmulDecodePart1 s profile off h1

#print axioms p256pointmulDecodeStartsComplete
#print axioms p256pointmulDecodeAtStarts

end Crypto.RISCV64.SailPort
