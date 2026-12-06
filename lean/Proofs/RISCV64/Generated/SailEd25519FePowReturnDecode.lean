import Proofs.RISCV64.Generated.SailEd25519FePowReturnDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519FePowReturnStarts : List Nat := ed25519fepowreturnDecodeStarts0

theorem ed25519fepowreturnDecodeStartsComplete : some (List.range (Crypto.Ed25519.FePow.RISCV64.instructions.drop 56).length) = some checkedEd25519FePowReturnStarts := by
  decide +kernel

theorem ed25519fepowreturnDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519FePowReturnStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.FePow.RISCV64.instructions.drop 56)) s off := by
  exact ed25519fepowreturnDecodePart0 s profile off h

#print axioms ed25519fepowreturnDecodeStartsComplete
#print axioms ed25519fepowreturnDecodeAtStarts

end Crypto.RISCV64.SailPort
