import Proofs.SHA512Block.SailSHA512SeedFinalPrefixDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512SeedFinalPrefixStarts : List Nat := sha512seedfinalprefixDecodeStarts0

theorem sha512seedfinalprefixDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.seedFinalPrefixImage.length) = some checkedSHA512SeedFinalPrefixStarts := by
  decide +kernel

theorem sha512seedfinalprefixDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512SeedFinalPrefixStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.seedFinalPrefixImage) s off := by
  exact sha512seedfinalprefixDecodePart0 s profile off h

#print axioms sha512seedfinalprefixDecodeStartsComplete
#print axioms sha512seedfinalprefixDecodeAtStarts

end Crypto.RISCV64.SailPort
