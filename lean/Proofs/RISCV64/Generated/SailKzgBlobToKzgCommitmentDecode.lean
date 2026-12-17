import Proofs.RISCV64.Generated.SailKzgBlobToKzgCommitmentDecode.Part0
import Proofs.RISCV64.Generated.SailKzgBlobToKzgCommitmentDecode.Part1
import Proofs.RISCV64.Generated.SailKzgBlobToKzgCommitmentDecode.Part2
import Proofs.RISCV64.Generated.SailKzgBlobToKzgCommitmentDecode.Part3
import Proofs.RISCV64.Generated.SailKzgBlobToKzgCommitmentDecode.Part4
import Proofs.RISCV64.Generated.SailKzgBlobToKzgCommitmentDecode.Part5

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgBlobToKzgCommitmentStarts : List Nat := kzgblobtokzgcommitmentDecodeStarts0 ++ (kzgblobtokzgcommitmentDecodeStarts1 ++ (kzgblobtokzgcommitmentDecodeStarts2 ++ (kzgblobtokzgcommitmentDecodeStarts3 ++ (kzgblobtokzgcommitmentDecodeStarts4 ++ (kzgblobtokzgcommitmentDecodeStarts5)))))

theorem kzgblobtokzgcommitmentDecodeStartsComplete : some (List.range Crypto.Kzg.BlobToKzgCommitment.riscvInstructions.length) = some checkedKzgBlobToKzgCommitmentStarts := by
  decide +kernel

theorem kzgblobtokzgcommitmentDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgBlobToKzgCommitmentStarts) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.BlobToKzgCommitment.riscvInstructions) s off := by
  simp only [checkedKzgBlobToKzgCommitmentStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5
  · exact kzgblobtokzgcommitmentDecodePart0 s profile off h0
  · exact kzgblobtokzgcommitmentDecodePart1 s profile off h1
  · exact kzgblobtokzgcommitmentDecodePart2 s profile off h2
  · exact kzgblobtokzgcommitmentDecodePart3 s profile off h3
  · exact kzgblobtokzgcommitmentDecodePart4 s profile off h4
  · exact kzgblobtokzgcommitmentDecodePart5 s profile off h5

#print axioms kzgblobtokzgcommitmentDecodeStartsComplete
#print axioms kzgblobtokzgcommitmentDecodeAtStarts

end Crypto.RISCV64.SailPort
