import Proofs.RISCV64.Generated.SailKzgComputeCellsAndKzgProofsDecode.Part0
import Proofs.RISCV64.Generated.SailKzgComputeCellsAndKzgProofsDecode.Part1
import Proofs.RISCV64.Generated.SailKzgComputeCellsAndKzgProofsDecode.Part2
import Proofs.RISCV64.Generated.SailKzgComputeCellsAndKzgProofsDecode.Part3
import Proofs.RISCV64.Generated.SailKzgComputeCellsAndKzgProofsDecode.Part4

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgComputeCellsAndKzgProofsStarts : List Nat := kzgcomputecellsandkzgproofsDecodeStarts0 ++ (kzgcomputecellsandkzgproofsDecodeStarts1 ++ (kzgcomputecellsandkzgproofsDecodeStarts2 ++ (kzgcomputecellsandkzgproofsDecodeStarts3 ++ (kzgcomputecellsandkzgproofsDecodeStarts4))))

theorem kzgcomputecellsandkzgproofsDecodeStartsComplete : some (List.range Crypto.Kzg.ComputeCellsAndKzgProofs.riscvInstructions.length) = some checkedKzgComputeCellsAndKzgProofsStarts := by
  decide +kernel

theorem kzgcomputecellsandkzgproofsDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgComputeCellsAndKzgProofsStarts) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.ComputeCellsAndKzgProofs.riscvInstructions) s off := by
  simp only [checkedKzgComputeCellsAndKzgProofsStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4
  · exact kzgcomputecellsandkzgproofsDecodePart0 s profile off h0
  · exact kzgcomputecellsandkzgproofsDecodePart1 s profile off h1
  · exact kzgcomputecellsandkzgproofsDecodePart2 s profile off h2
  · exact kzgcomputecellsandkzgproofsDecodePart3 s profile off h3
  · exact kzgcomputecellsandkzgproofsDecodePart4 s profile off h4

#print axioms kzgcomputecellsandkzgproofsDecodeStartsComplete
#print axioms kzgcomputecellsandkzgproofsDecodeAtStarts

end Crypto.RISCV64.SailPort
