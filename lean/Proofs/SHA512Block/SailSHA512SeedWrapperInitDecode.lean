import Proofs.SHA512Block.SailSHA512SeedWrapperInitDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512SeedWrapperInitStarts : List Nat := sha512seedwrapperinitDecodeStarts0

theorem sha512seedwrapperinitDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.seedWrapperInitImage.length) = some checkedSHA512SeedWrapperInitStarts := by
  decide +kernel

theorem sha512seedwrapperinitDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512SeedWrapperInitStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.seedWrapperInitImage) s off := by
  exact sha512seedwrapperinitDecodePart0 s profile off h

#print axioms sha512seedwrapperinitDecodeStartsComplete
#print axioms sha512seedwrapperinitDecodeAtStarts

end Crypto.RISCV64.SailPort
