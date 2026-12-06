import Proofs.Ed25519PublicKey.SailEd25519EncodeYDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519EncodeYStarts : List Nat := ed25519encodeyDecodeStarts0

theorem ed25519encodeyDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.encodeYImage.length) = some checkedEd25519EncodeYStarts := by
  decide +kernel

theorem ed25519encodeyDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519EncodeYStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.encodeYImage) s off := by
  exact ed25519encodeyDecodePart0 s profile off h

#print axioms ed25519encodeyDecodeStartsComplete
#print axioms ed25519encodeyDecodeAtStarts

end Crypto.RISCV64.SailPort
