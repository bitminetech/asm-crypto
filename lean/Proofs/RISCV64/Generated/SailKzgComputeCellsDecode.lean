import Proofs.RISCV64.Generated.SailKzgComputeCellsDecode.Part0
import Proofs.RISCV64.Generated.SailKzgComputeCellsDecode.Part1
import Proofs.RISCV64.Generated.SailKzgComputeCellsDecode.Part2
import Proofs.RISCV64.Generated.SailKzgComputeCellsDecode.Part3
import Proofs.RISCV64.Generated.SailKzgComputeCellsDecode.Part4

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgComputeCellsStarts : List Nat := kzgcomputecellsDecodeStarts0 ++ (kzgcomputecellsDecodeStarts1 ++ (kzgcomputecellsDecodeStarts2 ++ (kzgcomputecellsDecodeStarts3 ++ (kzgcomputecellsDecodeStarts4))))

theorem kzgcomputecellsDecodeStartsComplete : some (List.range Crypto.Kzg.ComputeCells.riscvInstructions.length) = some checkedKzgComputeCellsStarts := by
  decide +kernel

theorem kzgcomputecellsDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgComputeCellsStarts) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.ComputeCells.riscvInstructions) s off := by
  simp only [checkedKzgComputeCellsStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4
  · exact kzgcomputecellsDecodePart0 s profile off h0
  · exact kzgcomputecellsDecodePart1 s profile off h1
  · exact kzgcomputecellsDecodePart2 s profile off h2
  · exact kzgcomputecellsDecodePart3 s profile off h3
  · exact kzgcomputecellsDecodePart4 s profile off h4

#print axioms kzgcomputecellsDecodeStartsComplete
#print axioms kzgcomputecellsDecodeAtStarts

end Crypto.RISCV64.SailPort
