import Proofs.RISCV64.Generated.SailBlsXmdOuterDecode.Part0
import Proofs.RISCV64.Generated.SailBlsXmdOuterDecode.Part1
import Proofs.RISCV64.Generated.SailBlsXmdOuterDecode.Part2
import Proofs.RISCV64.Generated.SailBlsXmdOuterDecode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsXmdOuterStarts : List Nat := blsxmdouterDecodeStarts0 ++ (blsxmdouterDecodeStarts1 ++ (blsxmdouterDecodeStarts2 ++ (blsxmdouterDecodeStarts3)))

theorem blsxmdouterDecodeStartsComplete : some (List.range Crypto.BlsXmd.RISCV64.outerInstructions.length) = some checkedBlsXmdOuterStarts := by
  decide +kernel

theorem blsxmdouterDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsXmdOuterStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsXmd.RISCV64.outerInstructions) s off := by
  simp only [checkedBlsXmdOuterStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact blsxmdouterDecodePart0 s profile off h0
  · exact blsxmdouterDecodePart1 s profile off h1
  · exact blsxmdouterDecodePart2 s profile off h2
  · exact blsxmdouterDecodePart3 s profile off h3

#print axioms blsxmdouterDecodeStartsComplete
#print axioms blsxmdouterDecodeAtStarts

end Crypto.RISCV64.SailPort
