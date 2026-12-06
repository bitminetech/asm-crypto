import Proofs.Ed25519PublicKey.SailEd25519EncodeReturnDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519EncodeReturnStarts : List Nat := ed25519encodereturnDecodeStarts0

theorem ed25519encodereturnDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.encodeReturnImage.length) = some checkedEd25519EncodeReturnStarts := by
  decide +kernel

theorem ed25519encodereturnDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519EncodeReturnStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.encodeReturnImage) s off := by
  exact ed25519encodereturnDecodePart0 s profile off h

#print axioms ed25519encodereturnDecodeStartsComplete
#print axioms ed25519encodereturnDecodeAtStarts

end Crypto.RISCV64.SailPort
