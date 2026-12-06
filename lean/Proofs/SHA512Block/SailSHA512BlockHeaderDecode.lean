import Proofs.SHA512Block.SailSHA512BlockHeaderDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512BlockHeaderStarts : List Nat := sha512blockheaderDecodeStarts0

theorem sha512blockheaderDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.blockHeaderImage.length) = some checkedSHA512BlockHeaderStarts := by
  decide +kernel

theorem sha512blockheaderDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512BlockHeaderStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.blockHeaderImage) s off := by
  exact sha512blockheaderDecodePart0 s profile off h

#print axioms sha512blockheaderDecodeStartsComplete
#print axioms sha512blockheaderDecodeAtStarts

end Crypto.RISCV64.SailPort
