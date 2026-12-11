import Proofs.RISCV64.Generated.SailKzgFrFromDigestDecode.Part0
import Proofs.RISCV64.Generated.SailKzgFrFromDigestDecode.Part1
import Proofs.RISCV64.Generated.SailKzgFrFromDigestDecode.Part2
import Proofs.RISCV64.Generated.SailKzgFrFromDigestDecode.Part3
import Proofs.RISCV64.Generated.SailKzgFrFromDigestDecode.Part4
import Proofs.RISCV64.Generated.SailKzgFrFromDigestDecode.Part5
import Proofs.RISCV64.Generated.SailKzgFrFromDigestDecode.Part6
import Proofs.RISCV64.Generated.SailKzgFrFromDigestDecode.Part7

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgFrFromDigestStarts : List Nat := kzgfrfromdigestDecodeStarts0 ++ (kzgfrfromdigestDecodeStarts1 ++ (kzgfrfromdigestDecodeStarts2 ++ (kzgfrfromdigestDecodeStarts3 ++ (kzgfrfromdigestDecodeStarts4 ++ (kzgfrfromdigestDecodeStarts5 ++ (kzgfrfromdigestDecodeStarts6 ++ (kzgfrfromdigestDecodeStarts7)))))))

theorem kzgfrfromdigestDecodeStartsComplete : some (List.range Crypto.Kzg.FrFromDigest.riscvInstructions.length) = some checkedKzgFrFromDigestStarts := by
  decide +kernel

theorem kzgfrfromdigestDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgFrFromDigestStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromDigest.riscvInstructions) s off := by
  simp only [checkedKzgFrFromDigestStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact kzgfrfromdigestDecodePart0 s profile off h0
  · exact kzgfrfromdigestDecodePart1 s profile off h1
  · exact kzgfrfromdigestDecodePart2 s profile off h2
  · exact kzgfrfromdigestDecodePart3 s profile off h3
  · exact kzgfrfromdigestDecodePart4 s profile off h4
  · exact kzgfrfromdigestDecodePart5 s profile off h5
  · exact kzgfrfromdigestDecodePart6 s profile off h6
  · exact kzgfrfromdigestDecodePart7 s profile off h7

#print axioms kzgfrfromdigestDecodeStartsComplete
#print axioms kzgfrfromdigestDecodeAtStarts

end Crypto.RISCV64.SailPort
