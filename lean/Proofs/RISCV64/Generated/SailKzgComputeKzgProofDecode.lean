import Proofs.RISCV64.Generated.SailKzgComputeKzgProofDecode.Part0
import Proofs.RISCV64.Generated.SailKzgComputeKzgProofDecode.Part1
import Proofs.RISCV64.Generated.SailKzgComputeKzgProofDecode.Part2
import Proofs.RISCV64.Generated.SailKzgComputeKzgProofDecode.Part3
import Proofs.RISCV64.Generated.SailKzgComputeKzgProofDecode.Part4
import Proofs.RISCV64.Generated.SailKzgComputeKzgProofDecode.Part5

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgComputeKzgProofStarts : List Nat := kzgcomputekzgproofDecodeStarts0 ++ (kzgcomputekzgproofDecodeStarts1 ++ (kzgcomputekzgproofDecodeStarts2 ++ (kzgcomputekzgproofDecodeStarts3 ++ (kzgcomputekzgproofDecodeStarts4 ++ (kzgcomputekzgproofDecodeStarts5)))))

theorem kzgcomputekzgproofDecodeStartsComplete : some (List.range Crypto.Kzg.ComputeKzgProof.riscvInstructions.length) = some checkedKzgComputeKzgProofStarts := by
  decide +kernel

theorem kzgcomputekzgproofDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgComputeKzgProofStarts) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.ComputeKzgProof.riscvInstructions) s off := by
  simp only [checkedKzgComputeKzgProofStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5
  · exact kzgcomputekzgproofDecodePart0 s profile off h0
  · exact kzgcomputekzgproofDecodePart1 s profile off h1
  · exact kzgcomputekzgproofDecodePart2 s profile off h2
  · exact kzgcomputekzgproofDecodePart3 s profile off h3
  · exact kzgcomputekzgproofDecodePart4 s profile off h4
  · exact kzgcomputekzgproofDecodePart5 s profile off h5

#print axioms kzgcomputekzgproofDecodeStartsComplete
#print axioms kzgcomputekzgproofDecodeAtStarts

end Crypto.RISCV64.SailPort
