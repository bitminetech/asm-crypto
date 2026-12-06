import Proofs.SHA512Block.SailSHA512SeedUpdateCopySetupDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512SeedUpdateCopySetupStarts : List Nat := sha512seedupdatecopysetupDecodeStarts0

theorem sha512seedupdatecopysetupDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.seedUpdateCopySetupImage.length) = some checkedSHA512SeedUpdateCopySetupStarts := by
  decide +kernel

theorem sha512seedupdatecopysetupDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512SeedUpdateCopySetupStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.seedUpdateCopySetupImage) s off := by
  exact sha512seedupdatecopysetupDecodePart0 s profile off h

#print axioms sha512seedupdatecopysetupDecodeStartsComplete
#print axioms sha512seedupdatecopysetupDecodeAtStarts

end Crypto.RISCV64.SailPort
