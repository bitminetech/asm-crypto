import Proofs.RISCV64.Generated.SailP256ModMulDecode.Part0
import Proofs.RISCV64.Generated.SailP256ModMulDecode.Part1
import Proofs.RISCV64.Generated.SailP256ModMulDecode.Part2
import Proofs.RISCV64.Generated.SailP256ModMulDecode.Part3
import Proofs.RISCV64.Generated.SailP256ModMulDecode.Part4
import Proofs.RISCV64.Generated.SailP256ModMulDecode.Part5

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedP256ModMulStarts : List Nat := p256modmulDecodeStarts0 ++ (p256modmulDecodeStarts1 ++ (p256modmulDecodeStarts2 ++ (p256modmulDecodeStarts3 ++ (p256modmulDecodeStarts4 ++ (p256modmulDecodeStarts5)))))

theorem p256modmulDecodeStartsComplete : some (List.range Crypto.P256.ModMul.RISCV64.instructions.length) = some checkedP256ModMulStarts := by
  decide +kernel

theorem p256modmulDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedP256ModMulStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.ModMul.RISCV64.instructions) s off := by
  simp only [checkedP256ModMulStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5
  · exact p256modmulDecodePart0 s profile off h0
  · exact p256modmulDecodePart1 s profile off h1
  · exact p256modmulDecodePart2 s profile off h2
  · exact p256modmulDecodePart3 s profile off h3
  · exact p256modmulDecodePart4 s profile off h4
  · exact p256modmulDecodePart5 s profile off h5

#print axioms p256modmulDecodeStartsComplete
#print axioms p256modmulDecodeAtStarts

end Crypto.RISCV64.SailPort
