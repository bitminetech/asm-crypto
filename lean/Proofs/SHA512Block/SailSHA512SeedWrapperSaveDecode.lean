import Proofs.SHA512Block.SailSHA512SeedWrapperSaveDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512SeedWrapperSaveStarts : List Nat := sha512seedwrappersaveDecodeStarts0

theorem sha512seedwrappersaveDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.seedWrapperSave.length) = some checkedSHA512SeedWrapperSaveStarts := by
  decide +kernel

theorem sha512seedwrappersaveDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512SeedWrapperSaveStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.seedWrapperSave) s off := by
  exact sha512seedwrappersaveDecodePart0 s profile off h

#print axioms sha512seedwrappersaveDecodeStartsComplete
#print axioms sha512seedwrappersaveDecodeAtStarts

end Crypto.RISCV64.SailPort
