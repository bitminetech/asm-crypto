import Proofs.RISCV64.Generated.SailKzgFrCanonicalDecode.Part0
import Proofs.RISCV64.Generated.SailKzgFrCanonicalDecode.Part1
import Proofs.RISCV64.Generated.SailKzgFrCanonicalDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgFrCanonicalStarts : List Nat := kzgfrcanonicalDecodeStarts0 ++ (kzgfrcanonicalDecodeStarts1 ++ (kzgfrcanonicalDecodeStarts2))

theorem kzgfrcanonicalDecodeStartsComplete : some (List.range Crypto.Kzg.FrCanonical.riscvInstructions.length) = some checkedKzgFrCanonicalStarts := by
  decide +kernel

theorem kzgfrcanonicalDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgFrCanonicalStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrCanonical.riscvInstructions) s off := by
  simp only [checkedKzgFrCanonicalStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact kzgfrcanonicalDecodePart0 s profile off h0
  · exact kzgfrcanonicalDecodePart1 s profile off h1
  · exact kzgfrcanonicalDecodePart2 s profile off h2

#print axioms kzgfrcanonicalDecodeStartsComplete
#print axioms kzgfrcanonicalDecodeAtStarts

end Crypto.RISCV64.SailPort
