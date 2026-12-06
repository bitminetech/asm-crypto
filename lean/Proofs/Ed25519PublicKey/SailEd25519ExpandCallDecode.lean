import Proofs.Ed25519PublicKey.SailEd25519ExpandCallDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519ExpandCallStarts : List Nat := ed25519expandcallDecodeStarts0

theorem ed25519expandcallDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.expandCallImage.length) = some checkedEd25519ExpandCallStarts := by
  decide +kernel

theorem ed25519expandcallDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519ExpandCallStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.expandCallImage) s off := by
  exact ed25519expandcallDecodePart0 s profile off h

#print axioms ed25519expandcallDecodeStartsComplete
#print axioms ed25519expandcallDecodeAtStarts

end Crypto.RISCV64.SailPort
