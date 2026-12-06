import Proofs.SHA512Block.SailSHA512SeedUpdateInitialDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512SeedUpdateInitialStarts : List Nat := sha512seedupdateinitialDecodeStarts0

theorem sha512seedupdateinitialDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.seedUpdateInitialImage.length) = some checkedSHA512SeedUpdateInitialStarts := by
  decide +kernel

theorem sha512seedupdateinitialDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512SeedUpdateInitialStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.seedUpdateInitialImage) s off := by
  exact sha512seedupdateinitialDecodePart0 s profile off h

#print axioms sha512seedupdateinitialDecodeStartsComplete
#print axioms sha512seedupdateinitialDecodeAtStarts

end Crypto.RISCV64.SailPort
