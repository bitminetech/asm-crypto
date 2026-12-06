import Proofs.SHA512Block.SailSHA512SeedCopyMoveDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512SeedCopyMoveStarts : List Nat := sha512seedcopymoveDecodeStarts0

theorem sha512seedcopymoveDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.seedCopyMoveImage.length) = some checkedSHA512SeedCopyMoveStarts := by
  decide +kernel

theorem sha512seedcopymoveDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512SeedCopyMoveStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.seedCopyMoveImage) s off := by
  exact sha512seedcopymoveDecodePart0 s profile off h

#print axioms sha512seedcopymoveDecodeStartsComplete
#print axioms sha512seedcopymoveDecodeAtStarts

end Crypto.RISCV64.SailPort
