import Proofs.Ed25519PublicKey.SailEd25519EncodeXDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519EncodeXStarts : List Nat := ed25519encodexDecodeStarts0

theorem ed25519encodexDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.encodeXImage.length) = some checkedEd25519EncodeXStarts := by
  decide +kernel

theorem ed25519encodexDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519EncodeXStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.encodeXImage) s off := by
  exact ed25519encodexDecodePart0 s profile off h

#print axioms ed25519encodexDecodeStartsComplete
#print axioms ed25519encodexDecodeAtStarts

end Crypto.RISCV64.SailPort
