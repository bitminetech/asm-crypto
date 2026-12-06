import Proofs.SHA512Block.SailSHA512BlockGateDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512BlockGateStarts : List Nat := sha512blockgateDecodeStarts0

theorem sha512blockgateDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.blockGateImage.length) = some checkedSHA512BlockGateStarts := by
  decide +kernel

theorem sha512blockgateDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512BlockGateStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.blockGateImage) s off := by
  exact sha512blockgateDecodePart0 s profile off h

#print axioms sha512blockgateDecodeStartsComplete
#print axioms sha512blockgateDecodeAtStarts

end Crypto.RISCV64.SailPort
