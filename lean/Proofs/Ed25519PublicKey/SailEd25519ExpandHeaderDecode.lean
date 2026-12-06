import Proofs.Ed25519PublicKey.SailEd25519ExpandHeaderDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519ExpandHeaderStarts : List Nat := ed25519expandheaderDecodeStarts0

theorem ed25519expandheaderDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.expandHeaderImage.length) = some checkedEd25519ExpandHeaderStarts := by
  decide +kernel

theorem ed25519expandheaderDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519ExpandHeaderStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.expandHeaderImage) s off := by
  exact ed25519expandheaderDecodePart0 s profile off h

#print axioms ed25519expandheaderDecodeStartsComplete
#print axioms ed25519expandheaderDecodeAtStarts

end Crypto.RISCV64.SailPort
