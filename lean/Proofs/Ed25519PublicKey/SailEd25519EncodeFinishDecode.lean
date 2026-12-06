import Proofs.Ed25519PublicKey.SailEd25519EncodeFinishDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519EncodeFinishStarts : List Nat := ed25519encodefinishDecodeStarts0

theorem ed25519encodefinishDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.encodeFinishImage.length) = some checkedEd25519EncodeFinishStarts := by
  decide +kernel

theorem ed25519encodefinishDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519EncodeFinishStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.encodeFinishImage) s off := by
  exact ed25519encodefinishDecodePart0 s profile off h

#print axioms ed25519encodefinishDecodeStartsComplete
#print axioms ed25519encodefinishDecodeAtStarts

end Crypto.RISCV64.SailPort
