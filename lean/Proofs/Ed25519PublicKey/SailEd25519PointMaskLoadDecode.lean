import Proofs.Ed25519PublicKey.SailEd25519PointMaskLoadDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PointMaskLoadStarts : List Nat := ed25519pointmaskloadDecodeStarts0

theorem ed25519pointmaskloadDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.maskLoadImage.length) = some checkedEd25519PointMaskLoadStarts := by
  decide +kernel

theorem ed25519pointmaskloadDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PointMaskLoadStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.maskLoadImage) s off := by
  exact ed25519pointmaskloadDecodePart0 s profile off h

#print axioms ed25519pointmaskloadDecodeStartsComplete
#print axioms ed25519pointmaskloadDecodeAtStarts

end Crypto.RISCV64.SailPort
