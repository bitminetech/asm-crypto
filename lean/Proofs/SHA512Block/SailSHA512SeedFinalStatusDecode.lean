import Proofs.SHA512Block.SailSHA512SeedFinalStatusDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512SeedFinalStatusStarts : List Nat := sha512seedfinalstatusDecodeStarts0

theorem sha512seedfinalstatusDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.seedFinalizeStatusImage.length) = some checkedSHA512SeedFinalStatusStarts := by
  decide +kernel

theorem sha512seedfinalstatusDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512SeedFinalStatusStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.seedFinalizeStatusImage) s off := by
  exact sha512seedfinalstatusDecodePart0 s profile off h

#print axioms sha512seedfinalstatusDecodeStartsComplete
#print axioms sha512seedfinalstatusDecodeAtStarts

end Crypto.RISCV64.SailPort
