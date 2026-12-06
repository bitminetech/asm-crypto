import Proofs.SHA512Block.SailSHA512SeedWrapperStatusDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512SeedWrapperStatusStarts : List Nat := sha512seedwrapperstatusDecodeStarts0

theorem sha512seedwrapperstatusDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.seedWrapperStatusImage.length) = some checkedSHA512SeedWrapperStatusStarts := by
  decide +kernel

theorem sha512seedwrapperstatusDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512SeedWrapperStatusStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.seedWrapperStatusImage) s off := by
  exact sha512seedwrapperstatusDecodePart0 s profile off h

#print axioms sha512seedwrapperstatusDecodeStartsComplete
#print axioms sha512seedwrapperstatusDecodeAtStarts

end Crypto.RISCV64.SailPort
