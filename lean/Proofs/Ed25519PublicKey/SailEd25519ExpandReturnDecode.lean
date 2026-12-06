import Proofs.Ed25519PublicKey.SailEd25519ExpandReturnDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519ExpandReturnStarts : List Nat := ed25519expandreturnDecodeStarts0

theorem ed25519expandreturnDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.expandReturnImage.length) = some checkedEd25519ExpandReturnStarts := by
  decide +kernel

theorem ed25519expandreturnDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519ExpandReturnStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.expandReturnImage) s off := by
  exact ed25519expandreturnDecodePart0 s profile off h

#print axioms ed25519expandreturnDecodeStartsComplete
#print axioms ed25519expandreturnDecodeAtStarts

end Crypto.RISCV64.SailPort
