import Proofs.Ed25519PublicKey.SailEd25519PointSelectWordDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PointSelectWordStarts : List Nat := ed25519pointselectwordDecodeStarts0

theorem ed25519pointselectwordDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.pointSelectImage.length) = some checkedEd25519PointSelectWordStarts := by
  decide +kernel

theorem ed25519pointselectwordDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PointSelectWordStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.pointSelectImage) s off := by
  exact ed25519pointselectwordDecodePart0 s profile off h

#print axioms ed25519pointselectwordDecodeStartsComplete
#print axioms ed25519pointselectwordDecodeAtStarts

end Crypto.RISCV64.SailPort
