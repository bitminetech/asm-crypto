import Proofs.SHA512Block.SailSHA512SeedUpdateSaveDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512SeedUpdateSaveStarts : List Nat := sha512seedupdatesaveDecodeStarts0

theorem sha512seedupdatesaveDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.seedUpdateSaveImage.length) = some checkedSHA512SeedUpdateSaveStarts := by
  decide +kernel

theorem sha512seedupdatesaveDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512SeedUpdateSaveStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.seedUpdateSaveImage) s off := by
  exact sha512seedupdatesaveDecodePart0 s profile off h

#print axioms sha512seedupdatesaveDecodeStartsComplete
#print axioms sha512seedupdatesaveDecodeAtStarts

end Crypto.RISCV64.SailPort
