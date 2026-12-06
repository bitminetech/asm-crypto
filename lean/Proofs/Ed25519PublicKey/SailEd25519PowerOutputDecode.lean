import Proofs.Ed25519PublicKey.SailEd25519PowerOutputDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PowerOutputStarts : List Nat := ed25519poweroutputDecodeStarts0

theorem ed25519poweroutputDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.powerOutputImage.length) = some checkedEd25519PowerOutputStarts := by
  decide +kernel

theorem ed25519poweroutputDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PowerOutputStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.powerOutputImage) s off := by
  exact ed25519poweroutputDecodePart0 s profile off h

#print axioms ed25519poweroutputDecodeStartsComplete
#print axioms ed25519poweroutputDecodeAtStarts

end Crypto.RISCV64.SailPort
