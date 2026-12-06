import Proofs.SHA512Block.SailSHA512SeedUpdateStatusDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512SeedUpdateStatusStarts : List Nat := sha512seedupdatestatusDecodeStarts0

theorem sha512seedupdatestatusDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.seedUpdateStatusImage.length) = some checkedSHA512SeedUpdateStatusStarts := by
  decide +kernel

theorem sha512seedupdatestatusDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512SeedUpdateStatusStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.seedUpdateStatusImage) s off := by
  exact sha512seedupdatestatusDecodePart0 s profile off h

#print axioms sha512seedupdatestatusDecodeStartsComplete
#print axioms sha512seedupdatestatusDecodeAtStarts

end Crypto.RISCV64.SailPort
