import Proofs.Ed25519PublicKey.SailEd25519PointMulReturnDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PointMulReturnStarts : List Nat := ed25519pointmulreturnDecodeStarts0

theorem ed25519pointmulreturnDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.pointMulReturnImage.length) = some checkedEd25519PointMulReturnStarts := by
  decide +kernel

theorem ed25519pointmulreturnDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PointMulReturnStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.pointMulReturnImage) s off := by
  exact ed25519pointmulreturnDecodePart0 s profile off h

#print axioms ed25519pointmulreturnDecodeStartsComplete
#print axioms ed25519pointmulreturnDecodeAtStarts

end Crypto.RISCV64.SailPort
