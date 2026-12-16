import Proofs.RISCV64.Generated.SailKzgExtendedCellsDecode.Part0
import Proofs.RISCV64.Generated.SailKzgExtendedCellsDecode.Part1
import Proofs.RISCV64.Generated.SailKzgExtendedCellsDecode.Part2
import Proofs.RISCV64.Generated.SailKzgExtendedCellsDecode.Part3
import Proofs.RISCV64.Generated.SailKzgExtendedCellsDecode.Part4

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgExtendedCellsStarts : List Nat := kzgextendedcellsDecodeStarts0 ++ (kzgextendedcellsDecodeStarts1 ++ (kzgextendedcellsDecodeStarts2 ++ (kzgextendedcellsDecodeStarts3 ++ (kzgextendedcellsDecodeStarts4))))

theorem kzgextendedcellsDecodeStartsComplete : some (List.range Crypto.Kzg.ExtendedCells.riscvInstructions.length) = some checkedKzgExtendedCellsStarts := by
  decide +kernel

theorem kzgextendedcellsDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgExtendedCellsStarts) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.ExtendedCells.riscvInstructions) s off := by
  simp only [checkedKzgExtendedCellsStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4
  · exact kzgextendedcellsDecodePart0 s profile off h0
  · exact kzgextendedcellsDecodePart1 s profile off h1
  · exact kzgextendedcellsDecodePart2 s profile off h2
  · exact kzgextendedcellsDecodePart3 s profile off h3
  · exact kzgextendedcellsDecodePart4 s profile off h4

#print axioms kzgextendedcellsDecodeStartsComplete
#print axioms kzgextendedcellsDecodeAtStarts

end Crypto.RISCV64.SailPort
