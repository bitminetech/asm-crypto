import Proofs.Ed25519Expand.SailEd25519ExpandCopyABIDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519ExpandCopyABIStarts : List Nat := ed25519expandcopyabiDecodeStarts0

theorem ed25519expandcopyabiDecodeStartsComplete : some (List.range Crypto.Ed25519.Expand.RISCV64.expandCopyImage.length) = some checkedEd25519ExpandCopyABIStarts := by
  decide +kernel

theorem ed25519expandcopyabiDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519ExpandCopyABIStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Expand.RISCV64.expandCopyImage) s off := by
  exact ed25519expandcopyabiDecodePart0 s profile off h

#print axioms ed25519expandcopyabiDecodeStartsComplete
#print axioms ed25519expandcopyabiDecodeAtStarts

end Crypto.RISCV64.SailPort
