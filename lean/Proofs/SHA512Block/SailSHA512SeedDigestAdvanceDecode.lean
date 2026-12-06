import Proofs.SHA512Block.SailSHA512SeedDigestAdvanceDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512SeedDigestAdvanceStarts : List Nat := sha512seeddigestadvanceDecodeStarts0

theorem sha512seeddigestadvanceDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.digestAdvanceImage.length) = some checkedSHA512SeedDigestAdvanceStarts := by
  decide +kernel

theorem sha512seeddigestadvanceDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512SeedDigestAdvanceStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.digestAdvanceImage) s off := by
  exact sha512seeddigestadvanceDecodePart0 s profile off h

#print axioms sha512seeddigestadvanceDecodeStartsComplete
#print axioms sha512seeddigestadvanceDecodeAtStarts

end Crypto.RISCV64.SailPort
