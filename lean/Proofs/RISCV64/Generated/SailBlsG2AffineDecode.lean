import Proofs.RISCV64.Generated.SailBlsG2AffineDecode.Part0
import Proofs.RISCV64.Generated.SailBlsG2AffineDecode.Part1
import Proofs.RISCV64.Generated.SailBlsG2AffineDecode.Part2
import Proofs.RISCV64.Generated.SailBlsG2AffineDecode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsG2AffineStarts : List Nat := blsg2affineDecodeStarts0 ++ (blsg2affineDecodeStarts1 ++ (blsg2affineDecodeStarts2 ++ (blsg2affineDecodeStarts3)))

theorem blsg2affineDecodeStartsComplete : some (List.range Crypto.BlsG2Affine.riscvInstructions.length) = some checkedBlsG2AffineStarts := by
  decide +kernel

theorem blsg2affineDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsG2AffineStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsG2Affine.riscvInstructions) s off := by
  simp only [checkedBlsG2AffineStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact blsg2affineDecodePart0 s profile off h0
  · exact blsg2affineDecodePart1 s profile off h1
  · exact blsg2affineDecodePart2 s profile off h2
  · exact blsg2affineDecodePart3 s profile off h3

#print axioms blsg2affineDecodeStartsComplete
#print axioms blsg2affineDecodeAtStarts

end Crypto.RISCV64.SailPort
