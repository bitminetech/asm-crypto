import Proofs.SHA512Block.SailSHA512SeedUpdateReturnDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512SeedUpdateReturnStarts : List Nat := sha512seedupdatereturnDecodeStarts0

theorem sha512seedupdatereturnDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.seedUpdateReturnImage.length) = some checkedSHA512SeedUpdateReturnStarts := by
  decide +kernel

theorem sha512seedupdatereturnDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512SeedUpdateReturnStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.seedUpdateReturnImage) s off := by
  exact sha512seedupdatereturnDecodePart0 s profile off h

#print axioms sha512seedupdatereturnDecodeStartsComplete
#print axioms sha512seedupdatereturnDecodeAtStarts

end Crypto.RISCV64.SailPort
