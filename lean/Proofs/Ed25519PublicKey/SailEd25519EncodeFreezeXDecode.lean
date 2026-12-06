import Proofs.Ed25519PublicKey.SailEd25519EncodeFreezeXDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519EncodeFreezeXStarts : List Nat := ed25519encodefreezexDecodeStarts0

theorem ed25519encodefreezexDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.encodeFreezeXImage.length) = some checkedEd25519EncodeFreezeXStarts := by
  decide +kernel

theorem ed25519encodefreezexDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519EncodeFreezeXStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.encodeFreezeXImage) s off := by
  exact ed25519encodefreezexDecodePart0 s profile off h

#print axioms ed25519encodefreezexDecodeStartsComplete
#print axioms ed25519encodefreezexDecodeAtStarts

end Crypto.RISCV64.SailPort
