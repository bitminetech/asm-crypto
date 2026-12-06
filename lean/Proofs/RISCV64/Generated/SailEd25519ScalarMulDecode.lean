import Proofs.RISCV64.Generated.SailEd25519ScalarMulDecode.Part0
import Proofs.RISCV64.Generated.SailEd25519ScalarMulDecode.Part1
import Proofs.RISCV64.Generated.SailEd25519ScalarMulDecode.Part2
import Proofs.RISCV64.Generated.SailEd25519ScalarMulDecode.Part3
import Proofs.RISCV64.Generated.SailEd25519ScalarMulDecode.Part4
import Proofs.RISCV64.Generated.SailEd25519ScalarMulDecode.Part5

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519ScalarMulStarts : List Nat := ed25519scalarmulDecodeStarts0 ++ (ed25519scalarmulDecodeStarts1 ++ (ed25519scalarmulDecodeStarts2 ++ (ed25519scalarmulDecodeStarts3 ++ (ed25519scalarmulDecodeStarts4 ++ (ed25519scalarmulDecodeStarts5)))))

theorem ed25519scalarmulDecodeStartsComplete : some (List.range Crypto.Ed25519.ScalarMulImage.RISCV64.instructions.length) = some checkedEd25519ScalarMulStarts := by
  decide +kernel

theorem ed25519scalarmulDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519ScalarMulStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) s off := by
  simp only [checkedEd25519ScalarMulStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5
  · exact ed25519scalarmulDecodePart0 s profile off h0
  · exact ed25519scalarmulDecodePart1 s profile off h1
  · exact ed25519scalarmulDecodePart2 s profile off h2
  · exact ed25519scalarmulDecodePart3 s profile off h3
  · exact ed25519scalarmulDecodePart4 s profile off h4
  · exact ed25519scalarmulDecodePart5 s profile off h5

#print axioms ed25519scalarmulDecodeStartsComplete
#print axioms ed25519scalarmulDecodeAtStarts

end Crypto.RISCV64.SailPort
