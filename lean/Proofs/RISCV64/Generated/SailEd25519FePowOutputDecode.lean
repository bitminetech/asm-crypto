import Proofs.RISCV64.Generated.SailEd25519FePowOutputDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519FePowOutputStarts : List Nat := ed25519fepowoutputDecodeStarts0

theorem ed25519fepowoutputDecodeStartsComplete : some (List.range ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 47).take 8).length) = some checkedEd25519FePowOutputStarts := by
  decide +kernel

theorem ed25519fepowoutputDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519FePowOutputStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 47).take 8)) s off := by
  exact ed25519fepowoutputDecodePart0 s profile off h

#print axioms ed25519fepowoutputDecodeStartsComplete
#print axioms ed25519fepowoutputDecodeAtStarts

end Crypto.RISCV64.SailPort
