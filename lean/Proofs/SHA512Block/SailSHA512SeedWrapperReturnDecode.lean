import Proofs.SHA512Block.SailSHA512SeedWrapperReturnDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512SeedWrapperReturnStarts : List Nat := sha512seedwrapperreturnDecodeStarts0

theorem sha512seedwrapperreturnDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.seedWrapperReturn.length) = some checkedSHA512SeedWrapperReturnStarts := by
  decide +kernel

theorem sha512seedwrapperreturnDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512SeedWrapperReturnStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.seedWrapperReturn) s off := by
  exact sha512seedwrapperreturnDecodePart0 s profile off h

#print axioms sha512seedwrapperreturnDecodeStartsComplete
#print axioms sha512seedwrapperreturnDecodeAtStarts

end Crypto.RISCV64.SailPort
