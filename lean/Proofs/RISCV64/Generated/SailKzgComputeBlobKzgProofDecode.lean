import Proofs.RISCV64.Generated.SailKzgComputeBlobKzgProofDecode.Part0
import Proofs.RISCV64.Generated.SailKzgComputeBlobKzgProofDecode.Part1
import Proofs.RISCV64.Generated.SailKzgComputeBlobKzgProofDecode.Part2
import Proofs.RISCV64.Generated.SailKzgComputeBlobKzgProofDecode.Part3
import Proofs.RISCV64.Generated.SailKzgComputeBlobKzgProofDecode.Part4
import Proofs.RISCV64.Generated.SailKzgComputeBlobKzgProofDecode.Part5
import Proofs.RISCV64.Generated.SailKzgComputeBlobKzgProofDecode.Part6

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgComputeBlobKzgProofStarts : List Nat := kzgcomputeblobkzgproofDecodeStarts0 ++ (kzgcomputeblobkzgproofDecodeStarts1 ++ (kzgcomputeblobkzgproofDecodeStarts2 ++ (kzgcomputeblobkzgproofDecodeStarts3 ++ (kzgcomputeblobkzgproofDecodeStarts4 ++ (kzgcomputeblobkzgproofDecodeStarts5 ++ (kzgcomputeblobkzgproofDecodeStarts6))))))

theorem kzgcomputeblobkzgproofDecodeStartsComplete : some (List.range Crypto.Kzg.ComputeBlobKzgProof.riscvInstructions.length) = some checkedKzgComputeBlobKzgProofStarts := by
  decide +kernel

theorem kzgcomputeblobkzgproofDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgComputeBlobKzgProofStarts) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.ComputeBlobKzgProof.riscvInstructions) s off := by
  simp only [checkedKzgComputeBlobKzgProofStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · exact kzgcomputeblobkzgproofDecodePart0 s profile off h0
  · exact kzgcomputeblobkzgproofDecodePart1 s profile off h1
  · exact kzgcomputeblobkzgproofDecodePart2 s profile off h2
  · exact kzgcomputeblobkzgproofDecodePart3 s profile off h3
  · exact kzgcomputeblobkzgproofDecodePart4 s profile off h4
  · exact kzgcomputeblobkzgproofDecodePart5 s profile off h5
  · exact kzgcomputeblobkzgproofDecodePart6 s profile off h6

#print axioms kzgcomputeblobkzgproofDecodeStartsComplete
#print axioms kzgcomputeblobkzgproofDecodeAtStarts

end Crypto.RISCV64.SailPort
