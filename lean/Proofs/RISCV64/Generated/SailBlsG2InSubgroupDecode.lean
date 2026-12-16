import Proofs.RISCV64.Generated.SailBlsG2InSubgroupDecode.Part0
import Proofs.RISCV64.Generated.SailBlsG2InSubgroupDecode.Part1
import Proofs.RISCV64.Generated.SailBlsG2InSubgroupDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsG2InSubgroupStarts : List Nat := blsg2insubgroupDecodeStarts0 ++ (blsg2insubgroupDecodeStarts1 ++ (blsg2insubgroupDecodeStarts2))

theorem blsg2insubgroupDecodeStartsComplete : some (List.range Crypto.BlsG2InSubgroupImage.riscvInstructions.length) = some checkedBlsG2InSubgroupStarts := by
  decide +kernel

theorem blsg2insubgroupDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsG2InSubgroupStarts) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PointMul.RISCV64.decodeChunk Crypto.BlsG2InSubgroupImage.riscvInstructions) s off := by
  simp only [checkedBlsG2InSubgroupStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact blsg2insubgroupDecodePart0 s profile off h0
  · exact blsg2insubgroupDecodePart1 s profile off h1
  · exact blsg2insubgroupDecodePart2 s profile off h2

#print axioms blsg2insubgroupDecodeStartsComplete
#print axioms blsg2insubgroupDecodeAtStarts

end Crypto.RISCV64.SailPort
