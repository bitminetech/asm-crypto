import Proofs.SHA512Block.SailSHA512SeedFinalReturnDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512SeedFinalReturnStarts : List Nat := sha512seedfinalreturnDecodeStarts0

theorem sha512seedfinalreturnDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.seedFinalizeReturnImage.length) = some checkedSHA512SeedFinalReturnStarts := by
  decide +kernel

theorem sha512seedfinalreturnDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512SeedFinalReturnStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.seedFinalizeReturnImage) s off := by
  exact sha512seedfinalreturnDecodePart0 s profile off h

#print axioms sha512seedfinalreturnDecodeStartsComplete
#print axioms sha512seedfinalreturnDecodeAtStarts

end Crypto.RISCV64.SailPort
