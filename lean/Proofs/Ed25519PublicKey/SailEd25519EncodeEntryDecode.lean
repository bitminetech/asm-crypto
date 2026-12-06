import Proofs.Ed25519PublicKey.SailEd25519EncodeEntryDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519EncodeEntryStarts : List Nat := ed25519encodeentryDecodeStarts0

theorem ed25519encodeentryDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.encodeEntryImage.length) = some checkedEd25519EncodeEntryStarts := by
  decide +kernel

theorem ed25519encodeentryDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519EncodeEntryStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.encodeEntryImage) s off := by
  exact ed25519encodeentryDecodePart0 s profile off h

#print axioms ed25519encodeentryDecodeStartsComplete
#print axioms ed25519encodeentryDecodeAtStarts

end Crypto.RISCV64.SailPort
