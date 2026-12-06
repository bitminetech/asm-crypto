import Proofs.Ed25519PublicKey.SailEd25519ExpandSaveDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519ExpandSaveStarts : List Nat := ed25519expandsaveDecodeStarts0

theorem ed25519expandsaveDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.expandSaveImage.length) = some checkedEd25519ExpandSaveStarts := by
  decide +kernel

theorem ed25519expandsaveDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519ExpandSaveStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.expandSaveImage) s off := by
  exact ed25519expandsaveDecodePart0 s profile off h

#print axioms ed25519expandsaveDecodeStartsComplete
#print axioms ed25519expandsaveDecodeAtStarts

end Crypto.RISCV64.SailPort
