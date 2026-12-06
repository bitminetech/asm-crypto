import Proofs.SHA512Block.SailSHA512SeedUpdateCheckBlocksDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512SeedUpdateCheckBlocksStarts : List Nat := sha512seedupdatecheckblocksDecodeStarts0

theorem sha512seedupdatecheckblocksDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.seedUpdateCheckBlocksImage.length) = some checkedSHA512SeedUpdateCheckBlocksStarts := by
  decide +kernel

theorem sha512seedupdatecheckblocksDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512SeedUpdateCheckBlocksStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.seedUpdateCheckBlocksImage) s off := by
  exact sha512seedupdatecheckblocksDecodePart0 s profile off h

#print axioms sha512seedupdatecheckblocksDecodeStartsComplete
#print axioms sha512seedupdatecheckblocksDecodeAtStarts

end Crypto.RISCV64.SailPort
