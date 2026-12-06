import Proofs.Ed25519PublicKey.SailEd25519PublicKeyExpandDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PublicKeyExpandStarts : List Nat := ed25519publickeyexpandDecodeStarts0

theorem ed25519publickeyexpandDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.publicKeyExpandImage.length) = some checkedEd25519PublicKeyExpandStarts := by
  decide +kernel

theorem ed25519publickeyexpandDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PublicKeyExpandStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.publicKeyExpandImage) s off := by
  exact ed25519publickeyexpandDecodePart0 s profile off h

#print axioms ed25519publickeyexpandDecodeStartsComplete
#print axioms ed25519publickeyexpandDecodeAtStarts

end Crypto.RISCV64.SailPort
