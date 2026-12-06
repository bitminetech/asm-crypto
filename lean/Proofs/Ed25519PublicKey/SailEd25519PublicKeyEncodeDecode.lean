import Proofs.Ed25519PublicKey.SailEd25519PublicKeyEncodeDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PublicKeyEncodeStarts : List Nat := ed25519publickeyencodeDecodeStarts0

theorem ed25519publickeyencodeDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.publicKeyEncodeImage.length) = some checkedEd25519PublicKeyEncodeStarts := by
  decide +kernel

theorem ed25519publickeyencodeDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PublicKeyEncodeStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.publicKeyEncodeImage) s off := by
  exact ed25519publickeyencodeDecodePart0 s profile off h

#print axioms ed25519publickeyencodeDecodeStartsComplete
#print axioms ed25519publickeyencodeDecodeAtStarts

end Crypto.RISCV64.SailPort
