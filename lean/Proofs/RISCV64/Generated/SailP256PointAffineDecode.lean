import Proofs.RISCV64.Generated.SailP256PointAffineDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedP256PointAffineStarts : List Nat := p256pointaffineDecodeStarts0

theorem p256pointaffineDecodeStartsComplete : some (List.range Crypto.P256.PointAffineImage.RISCV64.instructions.length) = some checkedP256PointAffineStarts := by
  decide +kernel

theorem p256pointaffineDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedP256PointAffineStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.P256.PointAffineImage.RISCV64.instructions) s off := by
  exact p256pointaffineDecodePart0 s profile off h

#print axioms p256pointaffineDecodeStartsComplete
#print axioms p256pointaffineDecodeAtStarts

end Crypto.RISCV64.SailPort
