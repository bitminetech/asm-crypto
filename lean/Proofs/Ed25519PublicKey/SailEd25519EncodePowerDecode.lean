import Proofs.Ed25519PublicKey.SailEd25519EncodePowerDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519EncodePowerStarts : List Nat := ed25519encodepowerDecodeStarts0

theorem ed25519encodepowerDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.encodePowerImage.length) = some checkedEd25519EncodePowerStarts := by
  decide +kernel

theorem ed25519encodepowerDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519EncodePowerStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.encodePowerImage) s off := by
  exact ed25519encodepowerDecodePart0 s profile off h

#print axioms ed25519encodepowerDecodeStartsComplete
#print axioms ed25519encodepowerDecodeAtStarts

end Crypto.RISCV64.SailPort
