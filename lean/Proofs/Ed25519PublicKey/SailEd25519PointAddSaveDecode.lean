import Proofs.Ed25519PublicKey.SailEd25519PointAddSaveDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PointAddSaveStarts : List Nat := ed25519pointaddsaveDecodeStarts0

theorem ed25519pointaddsaveDecodeStartsComplete : some (List.range (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.firstImage .addition).length) = some checkedEd25519PointAddSaveStarts := by
  decide +kernel

theorem ed25519pointaddsaveDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PointAddSaveStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.firstImage .addition)) s off := by
  exact ed25519pointaddsaveDecodePart0 s profile off h

#print axioms ed25519pointaddsaveDecodeStartsComplete
#print axioms ed25519pointaddsaveDecodeAtStarts

end Crypto.RISCV64.SailPort
