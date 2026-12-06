import Proofs.Ed25519PublicKey.SailEd25519PointAddReturnDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PointAddReturnStarts : List Nat := ed25519pointaddreturnDecodeStarts0

theorem ed25519pointaddreturnDecodeStartsComplete : some (List.range (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .addition).length) = some checkedEd25519PointAddReturnStarts := by
  decide +kernel

theorem ed25519pointaddreturnDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PointAddReturnStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .addition)) s off := by
  exact ed25519pointaddreturnDecodePart0 s profile off h

#print axioms ed25519pointaddreturnDecodeStartsComplete
#print axioms ed25519pointaddreturnDecodeAtStarts

end Crypto.RISCV64.SailPort
