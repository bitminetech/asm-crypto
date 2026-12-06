import Proofs.SHA512Block.SailSHA512BlockTailDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512BlockTailStarts : List Nat := sha512blocktailDecodeStarts0

theorem sha512blocktailDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.blockTailImage.length) = some checkedSHA512BlockTailStarts := by
  decide +kernel

theorem sha512blocktailDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512BlockTailStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.blockTailImage) s off := by
  exact sha512blocktailDecodePart0 s profile off h

#print axioms sha512blocktailDecodeStartsComplete
#print axioms sha512blocktailDecodeAtStarts

end Crypto.RISCV64.SailPort
