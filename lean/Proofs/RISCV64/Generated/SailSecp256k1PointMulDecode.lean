import Proofs.RISCV64.Generated.SailSecp256k1PointMulDecode.Part0
import Proofs.RISCV64.Generated.SailSecp256k1PointMulDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSecp256k1PointMulStarts : List Nat := secp256k1pointmulDecodeStarts0 ++ (secp256k1pointmulDecodeStarts1)

theorem secp256k1pointmulDecodeStartsComplete : some (List.range Crypto.Secp256k1.PointMulImage.RISCV64.instructions.length) = some checkedSecp256k1PointMulStarts := by
  decide +kernel

theorem secp256k1pointmulDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSecp256k1PointMulStarts) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PointMul.RISCV64.decodeChunk Crypto.Secp256k1.PointMulImage.RISCV64.instructions) s off := by
  simp only [checkedSecp256k1PointMulStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact secp256k1pointmulDecodePart0 s profile off h0
  · exact secp256k1pointmulDecodePart1 s profile off h1

#print axioms secp256k1pointmulDecodeStartsComplete
#print axioms secp256k1pointmulDecodeAtStarts

end Crypto.RISCV64.SailPort
