import Proofs.Ed25519PublicKey.SailEd25519PointMaskTailDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PointMaskTailStarts : List Nat := ed25519pointmasktailDecodeStarts0

theorem ed25519pointmasktailDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.maskTailImage.length) = some checkedEd25519PointMaskTailStarts := by
  decide +kernel

theorem ed25519pointmasktailDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PointMaskTailStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.maskTailImage) s off := by
  exact ed25519pointmasktailDecodePart0 s profile off h

#print axioms ed25519pointmasktailDecodeStartsComplete
#print axioms ed25519pointmasktailDecodeAtStarts

end Crypto.RISCV64.SailPort
