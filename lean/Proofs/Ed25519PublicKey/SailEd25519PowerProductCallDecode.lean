import Proofs.Ed25519PublicKey.SailEd25519PowerProductCallDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PowerProductCallStarts : List Nat := ed25519powerproductcallDecodeStarts0

theorem ed25519powerproductcallDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.powerProductCallImage.length) = some checkedEd25519PowerProductCallStarts := by
  decide +kernel

theorem ed25519powerproductcallDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PowerProductCallStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.powerProductCallImage) s off := by
  exact ed25519powerproductcallDecodePart0 s profile off h

#print axioms ed25519powerproductcallDecodeStartsComplete
#print axioms ed25519powerproductcallDecodeAtStarts

end Crypto.RISCV64.SailPort
