import Proofs.SHA512Block.SailSHA512SeedFinalChooseBlockDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512SeedFinalChooseBlockStarts : List Nat := sha512seedfinalchooseblockDecodeStarts0

theorem sha512seedfinalchooseblockDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.seedFinalChooseBlockImage.length) = some checkedSHA512SeedFinalChooseBlockStarts := by
  decide +kernel

theorem sha512seedfinalchooseblockDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512SeedFinalChooseBlockStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.seedFinalChooseBlockImage) s off := by
  exact sha512seedfinalchooseblockDecodePart0 s profile off h

#print axioms sha512seedfinalchooseblockDecodeStartsComplete
#print axioms sha512seedfinalchooseblockDecodeAtStarts

end Crypto.RISCV64.SailPort
