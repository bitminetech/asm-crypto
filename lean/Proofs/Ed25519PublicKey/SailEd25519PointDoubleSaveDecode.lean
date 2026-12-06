import Proofs.Ed25519PublicKey.SailEd25519PointDoubleSaveDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PointDoubleSaveStarts : List Nat := ed25519pointdoublesaveDecodeStarts0

theorem ed25519pointdoublesaveDecodeStartsComplete : some (List.range (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.firstImage .doubling).length) = some checkedEd25519PointDoubleSaveStarts := by
  decide +kernel

theorem ed25519pointdoublesaveDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PointDoubleSaveStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.firstImage .doubling)) s off := by
  exact ed25519pointdoublesaveDecodePart0 s profile off h

#print axioms ed25519pointdoublesaveDecodeStartsComplete
#print axioms ed25519pointdoublesaveDecodeAtStarts

end Crypto.RISCV64.SailPort
