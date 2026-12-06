import Proofs.SHA512Block.SailSHA512SeedWrapperFinalDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512SeedWrapperFinalStarts : List Nat := sha512seedwrapperfinalDecodeStarts0

theorem sha512seedwrapperfinalDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.seedWrapperFinalImage.length) = some checkedSHA512SeedWrapperFinalStarts := by
  decide +kernel

theorem sha512seedwrapperfinalDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512SeedWrapperFinalStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.seedWrapperFinalImage) s off := by
  exact sha512seedwrapperfinalDecodePart0 s profile off h

#print axioms sha512seedwrapperfinalDecodeStartsComplete
#print axioms sha512seedwrapperfinalDecodeAtStarts

end Crypto.RISCV64.SailPort
