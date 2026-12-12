import Proofs.RISCV64.Generated.SailKzgDomainQualifiedDecode.Part0
import Proofs.RISCV64.Generated.SailKzgDomainQualifiedDecode.Part1
import Proofs.RISCV64.Generated.SailKzgDomainQualifiedDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgDomainQualifiedStarts : List Nat := kzgdomainqualifiedDecodeStarts0 ++ (kzgdomainqualifiedDecodeStarts1 ++ (kzgdomainqualifiedDecodeStarts2))

theorem kzgdomainqualifiedDecodeStartsComplete : some (List.range Crypto.Kzg.Domain.Qualified.riscvInstructions.length) = some checkedKzgDomainQualifiedStarts := by
  decide +kernel

theorem kzgdomainqualifiedDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgDomainQualifiedStarts) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.Domain.Qualified.riscvInstructions) s off := by
  simp only [checkedKzgDomainQualifiedStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact kzgdomainqualifiedDecodePart0 s profile off h0
  · exact kzgdomainqualifiedDecodePart1 s profile off h1
  · exact kzgdomainqualifiedDecodePart2 s profile off h2

#print axioms kzgdomainqualifiedDecodeStartsComplete
#print axioms kzgdomainqualifiedDecodeAtStarts

end Crypto.RISCV64.SailPort
