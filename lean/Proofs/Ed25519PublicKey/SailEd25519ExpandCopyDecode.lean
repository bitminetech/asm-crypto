import Proofs.Ed25519PublicKey.SailEd25519ExpandCopyDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519ExpandCopyStarts : List Nat := ed25519expandcopyDecodeStarts0

theorem ed25519expandcopyDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.expandCopyImage.length) = some checkedEd25519ExpandCopyStarts := by
  decide +kernel

theorem ed25519expandcopyDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519ExpandCopyStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.expandCopyImage) s off := by
  exact ed25519expandcopyDecodePart0 s profile off h

#print axioms ed25519expandcopyDecodeStartsComplete
#print axioms ed25519expandcopyDecodeAtStarts

end Crypto.RISCV64.SailPort
