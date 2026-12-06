import Proofs.Ed25519PublicKey.SailEd25519PublicKeyReturnDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PublicKeyReturnStarts : List Nat := ed25519publickeyreturnDecodeStarts0

theorem ed25519publickeyreturnDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.publicKeyReturnImage.length) = some checkedEd25519PublicKeyReturnStarts := by
  decide +kernel

theorem ed25519publickeyreturnDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PublicKeyReturnStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.publicKeyReturnImage) s off := by
  exact ed25519publickeyreturnDecodePart0 s profile off h

#print axioms ed25519publickeyreturnDecodeStartsComplete
#print axioms ed25519publickeyreturnDecodeAtStarts

end Crypto.RISCV64.SailPort
