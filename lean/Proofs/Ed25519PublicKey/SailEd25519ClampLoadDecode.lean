import Proofs.Ed25519PublicKey.SailEd25519ClampLoadDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519ClampLoadStarts : List Nat := ed25519clamploadDecodeStarts0

theorem ed25519clamploadDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.clampLoadImage.length) = some checkedEd25519ClampLoadStarts := by
  decide +kernel

theorem ed25519clamploadDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519ClampLoadStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.clampLoadImage) s off := by
  exact ed25519clamploadDecodePart0 s profile off h

#print axioms ed25519clamploadDecodeStartsComplete
#print axioms ed25519clamploadDecodeAtStarts

end Crypto.RISCV64.SailPort
