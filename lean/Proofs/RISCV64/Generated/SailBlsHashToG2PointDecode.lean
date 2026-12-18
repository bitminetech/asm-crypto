import Proofs.RISCV64.Generated.SailBlsHashToG2PointDecode.Part0
import Proofs.RISCV64.Generated.SailBlsHashToG2PointDecode.Part1
import Proofs.RISCV64.Generated.SailBlsHashToG2PointDecode.Part2
import Proofs.RISCV64.Generated.SailBlsHashToG2PointDecode.Part3
import Proofs.RISCV64.Generated.SailBlsHashToG2PointDecode.Part4

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsHashToG2PointStarts : List Nat := blshashtog2pointDecodeStarts0 ++ (blshashtog2pointDecodeStarts1 ++ (blshashtog2pointDecodeStarts2 ++ (blshashtog2pointDecodeStarts3 ++ (blshashtog2pointDecodeStarts4))))

theorem blshashtog2pointDecodeStartsComplete : some (List.range Crypto.BlsIsoMapG2.riscvPointParentInstructions.length) = some checkedBlsHashToG2PointStarts := by
  decide +kernel

theorem blshashtog2pointDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsHashToG2PointStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsIsoMapG2.riscvPointParentInstructions) s off := by
  simp only [checkedBlsHashToG2PointStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4
  · exact blshashtog2pointDecodePart0 s profile off h0
  · exact blshashtog2pointDecodePart1 s profile off h1
  · exact blshashtog2pointDecodePart2 s profile off h2
  · exact blshashtog2pointDecodePart3 s profile off h3
  · exact blshashtog2pointDecodePart4 s profile off h4

#print axioms blshashtog2pointDecodeStartsComplete
#print axioms blshashtog2pointDecodeAtStarts

end Crypto.RISCV64.SailPort
