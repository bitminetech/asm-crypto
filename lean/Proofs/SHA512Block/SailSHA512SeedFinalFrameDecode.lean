import Proofs.SHA512Block.SailSHA512SeedFinalFrameDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512SeedFinalFrameStarts : List Nat := sha512seedfinalframeDecodeStarts0

theorem sha512seedfinalframeDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.seedFinalizeFrameImage.length) = some checkedSHA512SeedFinalFrameStarts := by
  decide +kernel

theorem sha512seedfinalframeDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512SeedFinalFrameStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.seedFinalizeFrameImage) s off := by
  exact sha512seedfinalframeDecodePart0 s profile off h

#print axioms sha512seedfinalframeDecodeStartsComplete
#print axioms sha512seedfinalframeDecodeAtStarts

end Crypto.RISCV64.SailPort
