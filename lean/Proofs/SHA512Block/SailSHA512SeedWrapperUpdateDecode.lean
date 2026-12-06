import Proofs.SHA512Block.SailSHA512SeedWrapperUpdateDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512SeedWrapperUpdateStarts : List Nat := sha512seedwrapperupdateDecodeStarts0

theorem sha512seedwrapperupdateDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.seedWrapperUpdateImage.length) = some checkedSHA512SeedWrapperUpdateStarts := by
  decide +kernel

theorem sha512seedwrapperupdateDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512SeedWrapperUpdateStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.seedWrapperUpdateImage) s off := by
  exact sha512seedwrapperupdateDecodePart0 s profile off h

#print axioms sha512seedwrapperupdateDecodeStartsComplete
#print axioms sha512seedwrapperupdateDecodeAtStarts

end Crypto.RISCV64.SailPort
