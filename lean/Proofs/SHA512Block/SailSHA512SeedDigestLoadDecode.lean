import Proofs.SHA512Block.SailSHA512SeedDigestLoadDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512SeedDigestLoadStarts : List Nat := sha512seeddigestloadDecodeStarts0

theorem sha512seeddigestloadDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.digestLoadImage.length) = some checkedSHA512SeedDigestLoadStarts := by
  decide +kernel

theorem sha512seeddigestloadDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512SeedDigestLoadStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.digestLoadImage) s off := by
  exact sha512seeddigestloadDecodePart0 s profile off h

#print axioms sha512seeddigestloadDecodeStartsComplete
#print axioms sha512seeddigestloadDecodeAtStarts

end Crypto.RISCV64.SailPort
