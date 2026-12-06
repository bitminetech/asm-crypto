import Proofs.SHA512Block.SailSHA512SeedPadBodyDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512SeedPadBodyStarts : List Nat := sha512seedpadbodyDecodeStarts0

theorem sha512seedpadbodyDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.seedPadBodyImage.length) = some checkedSHA512SeedPadBodyStarts := by
  decide +kernel

theorem sha512seedpadbodyDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512SeedPadBodyStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.seedPadBodyImage) s off := by
  exact sha512seedpadbodyDecodePart0 s profile off h

#print axioms sha512seedpadbodyDecodeStartsComplete
#print axioms sha512seedpadbodyDecodeAtStarts

end Crypto.RISCV64.SailPort
