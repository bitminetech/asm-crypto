import Proofs.RISCV64.Generated.SailKzgQuotientInDomainDecode.Part0
import Proofs.RISCV64.Generated.SailKzgQuotientInDomainDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgQuotientInDomainStarts : List Nat := kzgquotientindomainDecodeStarts0 ++ (kzgquotientindomainDecodeStarts1)

theorem kzgquotientindomainDecodeStartsComplete : some (List.range Crypto.Kzg.QuotientInDomain.Image.riscvInstructions.length) = some checkedKzgQuotientInDomainStarts := by
  decide +kernel

theorem kzgquotientindomainDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgQuotientInDomainStarts) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.P256.PointMul.RISCV64.decodeChunk Crypto.Kzg.QuotientInDomain.Image.riscvInstructions) s off := by
  simp only [checkedKzgQuotientInDomainStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact kzgquotientindomainDecodePart0 s profile off h0
  · exact kzgquotientindomainDecodePart1 s profile off h1

#print axioms kzgquotientindomainDecodeStartsComplete
#print axioms kzgquotientindomainDecodeAtStarts

end Crypto.RISCV64.SailPort
