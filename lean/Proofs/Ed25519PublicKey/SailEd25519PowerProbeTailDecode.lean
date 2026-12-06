import Proofs.Ed25519PublicKey.SailEd25519PowerProbeTailDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PowerProbeTailStarts : List Nat := ed25519powerprobetailDecodeStarts0

theorem ed25519powerprobetailDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.powerProbeTailImage.length) = some checkedEd25519PowerProbeTailStarts := by
  decide +kernel

theorem ed25519powerprobetailDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PowerProbeTailStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.powerProbeTailImage) s off := by
  exact ed25519powerprobetailDecodePart0 s profile off h

#print axioms ed25519powerprobetailDecodeStartsComplete
#print axioms ed25519powerprobetailDecodeAtStarts

end Crypto.RISCV64.SailPort
