import Proofs.Ed25519PublicKey.SailEd25519PowerProbeLoadDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PowerProbeLoadStarts : List Nat := ed25519powerprobeloadDecodeStarts0

theorem ed25519powerprobeloadDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.powerProbeLoadImage.length) = some checkedEd25519PowerProbeLoadStarts := by
  decide +kernel

theorem ed25519powerprobeloadDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PowerProbeLoadStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.powerProbeLoadImage) s off := by
  exact ed25519powerprobeloadDecodePart0 s profile off h

#print axioms ed25519powerprobeloadDecodeStartsComplete
#print axioms ed25519powerprobeloadDecodeAtStarts

end Crypto.RISCV64.SailPort
