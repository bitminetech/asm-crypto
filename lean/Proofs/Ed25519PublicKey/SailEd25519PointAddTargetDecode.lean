import Proofs.Ed25519PublicKey.SailEd25519PointAddTargetDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PointAddTargetStarts : List Nat := ed25519pointaddtargetDecodeStarts0

theorem ed25519pointaddtargetDecodeStartsComplete : some (List.range (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.targetImage .addition).length) = some checkedEd25519PointAddTargetStarts := by
  decide +kernel

theorem ed25519pointaddtargetDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PointAddTargetStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.targetImage .addition)) s off := by
  exact ed25519pointaddtargetDecodePart0 s profile off h

#print axioms ed25519pointaddtargetDecodeStartsComplete
#print axioms ed25519pointaddtargetDecodeAtStarts

end Crypto.RISCV64.SailPort
