import Proofs.X25519Cswap.Generated.SailX25519CswapDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedX25519CswapStarts : List Nat := x25519cswapDecodeStarts0

theorem x25519cswapDecodeStartsComplete : some (List.range Crypto.X25519Cswap.RISCV64.instructions.length) = some checkedX25519CswapStarts := by
  decide +kernel

theorem x25519cswapDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedX25519CswapStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519Cswap.RISCV64.instructions) s off := by
  exact x25519cswapDecodePart0 s profile off h

#print axioms x25519cswapDecodeStartsComplete
#print axioms x25519cswapDecodeAtStarts

end Crypto.RISCV64.SailPort
