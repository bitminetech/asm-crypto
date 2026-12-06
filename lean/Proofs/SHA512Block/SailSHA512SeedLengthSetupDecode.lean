import Proofs.SHA512Block.SailSHA512SeedLengthSetupDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512SeedLengthSetupStarts : List Nat := sha512seedlengthsetupDecodeStarts0

theorem sha512seedlengthsetupDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.lengthSetupImage.length) = some checkedSHA512SeedLengthSetupStarts := by
  decide +kernel

theorem sha512seedlengthsetupDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512SeedLengthSetupStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.lengthSetupImage) s off := by
  exact sha512seedlengthsetupDecodePart0 s profile off h

#print axioms sha512seedlengthsetupDecodeStartsComplete
#print axioms sha512seedlengthsetupDecodeAtStarts

end Crypto.RISCV64.SailPort
