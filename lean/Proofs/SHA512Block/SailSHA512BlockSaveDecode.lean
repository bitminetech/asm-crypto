import Proofs.SHA512Block.SailSHA512BlockSaveDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512BlockSaveStarts : List Nat := sha512blocksaveDecodeStarts0

theorem sha512blocksaveDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.blockSaveImage.length) = some checkedSHA512BlockSaveStarts := by
  decide +kernel

theorem sha512blocksaveDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512BlockSaveStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.blockSaveImage) s off := by
  exact sha512blocksaveDecodePart0 s profile off h

#print axioms sha512blocksaveDecodeStartsComplete
#print axioms sha512blocksaveDecodeAtStarts

end Crypto.RISCV64.SailPort
