import Proofs.RISCV64.Generated.SailSecp256k1PointAffineDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSecp256k1PointAffineStarts : List Nat := secp256k1pointaffineDecodeStarts0

theorem secp256k1pointaffineDecodeStartsComplete : some (List.range Crypto.Secp256k1.PointAffineImage.RISCV64.instructions.length) = some checkedSecp256k1PointAffineStarts := by
  decide +kernel

theorem secp256k1pointaffineDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSecp256k1PointAffineStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointAffineImage.RISCV64.instructions) s off := by
  exact secp256k1pointaffineDecodePart0 s profile off h

#print axioms secp256k1pointaffineDecodeStartsComplete
#print axioms secp256k1pointaffineDecodeAtStarts

end Crypto.RISCV64.SailPort
