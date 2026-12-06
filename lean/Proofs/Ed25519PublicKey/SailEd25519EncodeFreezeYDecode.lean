import Proofs.Ed25519PublicKey.SailEd25519EncodeFreezeYDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519EncodeFreezeYStarts : List Nat := ed25519encodefreezeyDecodeStarts0

theorem ed25519encodefreezeyDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.encodeFreezeYImage.length) = some checkedEd25519EncodeFreezeYStarts := by
  decide +kernel

theorem ed25519encodefreezeyDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519EncodeFreezeYStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.encodeFreezeYImage) s off := by
  exact ed25519encodefreezeyDecodePart0 s profile off h

#print axioms ed25519encodefreezeyDecodeStartsComplete
#print axioms ed25519encodefreezeyDecodeAtStarts

end Crypto.RISCV64.SailPort
