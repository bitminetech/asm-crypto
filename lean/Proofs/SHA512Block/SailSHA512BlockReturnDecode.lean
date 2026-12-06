import Proofs.SHA512Block.SailSHA512BlockReturnDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512BlockReturnStarts : List Nat := sha512blockreturnDecodeStarts0

theorem sha512blockreturnDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.blockReturnImage.length) = some checkedSHA512BlockReturnStarts := by
  decide +kernel

theorem sha512blockreturnDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512BlockReturnStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.blockReturnImage) s off := by
  exact sha512blockreturnDecodePart0 s profile off h

#print axioms sha512blockreturnDecodeStartsComplete
#print axioms sha512blockreturnDecodeAtStarts

end Crypto.RISCV64.SailPort
