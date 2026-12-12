import Proofs.Ed25519Expand.SailEd25519ExpandHeaderABIDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519ExpandHeaderABIStarts : List Nat := ed25519expandheaderabiDecodeStarts0

theorem ed25519expandheaderabiDecodeStartsComplete : some (List.range Crypto.Ed25519.Expand.RISCV64.expandHeaderImage.length) = some checkedEd25519ExpandHeaderABIStarts := by
  decide +kernel

theorem ed25519expandheaderabiDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519ExpandHeaderABIStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Expand.RISCV64.expandHeaderImage) s off := by
  exact ed25519expandheaderabiDecodePart0 s profile off h

#print axioms ed25519expandheaderabiDecodeStartsComplete
#print axioms ed25519expandheaderabiDecodeAtStarts

end Crypto.RISCV64.SailPort
