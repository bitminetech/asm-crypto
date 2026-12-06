import Proofs.Ed25519PublicKey.SailEd25519PointDoubleTargetDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PointDoubleTargetStarts : List Nat := ed25519pointdoubletargetDecodeStarts0

theorem ed25519pointdoubletargetDecodeStartsComplete : some (List.range (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.targetImage .doubling).length) = some checkedEd25519PointDoubleTargetStarts := by
  decide +kernel

theorem ed25519pointdoubletargetDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PointDoubleTargetStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.targetImage .doubling)) s off := by
  exact ed25519pointdoubletargetDecodePart0 s profile off h

#print axioms ed25519pointdoubletargetDecodeStartsComplete
#print axioms ed25519pointdoubletargetDecodeAtStarts

end Crypto.RISCV64.SailPort
