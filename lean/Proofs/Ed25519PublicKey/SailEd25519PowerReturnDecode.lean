import Proofs.Ed25519PublicKey.SailEd25519PowerReturnDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PowerReturnStarts : List Nat := ed25519powerreturnDecodeStarts0

theorem ed25519powerreturnDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.powerReturnImage.length) = some checkedEd25519PowerReturnStarts := by
  decide +kernel

theorem ed25519powerreturnDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PowerReturnStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.powerReturnImage) s off := by
  exact ed25519powerreturnDecodePart0 s profile off h

#print axioms ed25519powerreturnDecodeStartsComplete
#print axioms ed25519powerreturnDecodeAtStarts

end Crypto.RISCV64.SailPort
