import Proofs.RISCV64.Generated.SailEd25519PointMulDecode.Part0
import Proofs.RISCV64.Generated.SailEd25519PointMulDecode.Part1
import Proofs.RISCV64.Generated.SailEd25519PointMulDecode.Part2
import Proofs.RISCV64.Generated.SailEd25519PointMulDecode.Part3
import Proofs.RISCV64.Generated.SailEd25519PointMulDecode.Part4
import Proofs.RISCV64.Generated.SailEd25519PointMulDecode.Part5
import Proofs.RISCV64.Generated.SailEd25519PointMulDecode.Part6
import Proofs.RISCV64.Generated.SailEd25519PointMulDecode.Part7

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PointMulStarts : List Nat := ed25519pointmulDecodeStarts0 ++ (ed25519pointmulDecodeStarts1 ++ (ed25519pointmulDecodeStarts2 ++ (ed25519pointmulDecodeStarts3 ++ (ed25519pointmulDecodeStarts4 ++ (ed25519pointmulDecodeStarts5 ++ (ed25519pointmulDecodeStarts6 ++ (ed25519pointmulDecodeStarts7)))))))

theorem ed25519pointmulDecodeStartsComplete : some (List.range Crypto.Ed25519.PointMul.RISCV64.instructions.length) = some checkedEd25519PointMulStarts := by
  decide +kernel

theorem ed25519pointmulDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PointMulStarts) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointMul.RISCV64.instructions) s off := by
  simp only [checkedEd25519PointMulStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact ed25519pointmulDecodePart0 s profile off h0
  · exact ed25519pointmulDecodePart1 s profile off h1
  · exact ed25519pointmulDecodePart2 s profile off h2
  · exact ed25519pointmulDecodePart3 s profile off h3
  · exact ed25519pointmulDecodePart4 s profile off h4
  · exact ed25519pointmulDecodePart5 s profile off h5
  · exact ed25519pointmulDecodePart6 s profile off h6
  · exact ed25519pointmulDecodePart7 s profile off h7

#print axioms ed25519pointmulDecodeStartsComplete
#print axioms ed25519pointmulDecodeAtStarts

end Crypto.RISCV64.SailPort
