import Proofs.RISCV64.Generated.SailKzgRootsOfUnityQualifiedDecode.Part0
import Proofs.RISCV64.Generated.SailKzgRootsOfUnityQualifiedDecode.Part1
import Proofs.RISCV64.Generated.SailKzgRootsOfUnityQualifiedDecode.Part2
import Proofs.RISCV64.Generated.SailKzgRootsOfUnityQualifiedDecode.Part3
import Proofs.RISCV64.Generated.SailKzgRootsOfUnityQualifiedDecode.Part4
import Proofs.RISCV64.Generated.SailKzgRootsOfUnityQualifiedDecode.Part5

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgRootsOfUnityQualifiedStarts : List Nat := kzgrootsofunityqualifiedDecodeStarts0 ++ (kzgrootsofunityqualifiedDecodeStarts1 ++ (kzgrootsofunityqualifiedDecodeStarts2 ++ (kzgrootsofunityqualifiedDecodeStarts3 ++ (kzgrootsofunityqualifiedDecodeStarts4 ++ (kzgrootsofunityqualifiedDecodeStarts5)))))

theorem kzgrootsofunityqualifiedDecodeStartsComplete : some (List.range Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions.length) = some checkedKzgRootsOfUnityQualifiedStarts := by
  decide +kernel

theorem kzgrootsofunityqualifiedDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgRootsOfUnityQualifiedStarts) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.RootsOfUnity.Qualified.riscvInstructions) s off := by
  simp only [checkedKzgRootsOfUnityQualifiedStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5
  · exact kzgrootsofunityqualifiedDecodePart0 s profile off h0
  · exact kzgrootsofunityqualifiedDecodePart1 s profile off h1
  · exact kzgrootsofunityqualifiedDecodePart2 s profile off h2
  · exact kzgrootsofunityqualifiedDecodePart3 s profile off h3
  · exact kzgrootsofunityqualifiedDecodePart4 s profile off h4
  · exact kzgrootsofunityqualifiedDecodePart5 s profile off h5

#print axioms kzgrootsofunityqualifiedDecodeStartsComplete
#print axioms kzgrootsofunityqualifiedDecodeAtStarts

end Crypto.RISCV64.SailPort
