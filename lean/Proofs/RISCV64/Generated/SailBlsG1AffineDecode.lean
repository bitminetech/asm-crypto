import Proofs.RISCV64.Generated.SailBlsG1AffineDecode.Part0
import Proofs.RISCV64.Generated.SailBlsG1AffineDecode.Part1
import Proofs.RISCV64.Generated.SailBlsG1AffineDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsG1AffineStarts : List Nat := blsg1affineDecodeStarts0 ++ (blsg1affineDecodeStarts1 ++ (blsg1affineDecodeStarts2))

theorem blsg1affineDecodeStartsComplete : some (List.range Crypto.BlsG1Affine.riscvInstructions.length) = some checkedBlsG1AffineStarts := by
  decide +kernel

theorem blsg1affineDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsG1AffineStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsG1Affine.riscvInstructions) s off := by
  simp only [checkedBlsG1AffineStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact blsg1affineDecodePart0 s profile off h0
  · exact blsg1affineDecodePart1 s profile off h1
  · exact blsg1affineDecodePart2 s profile off h2

#print axioms blsg1affineDecodeStartsComplete
#print axioms blsg1affineDecodeAtStarts

end Crypto.RISCV64.SailPort
