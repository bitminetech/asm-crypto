import Proofs.RISCV64.Generated.SailEd25519ScalarReduceDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519ScalarReduceStarts : List Nat := ed25519scalarreduceDecodeStarts0

theorem ed25519scalarreduceDecodeStartsComplete : some (List.range Crypto.Ed25519.ScalarReduceImage.RISCV64.instructions.length) = some checkedEd25519ScalarReduceStarts := by
  decide +kernel

theorem ed25519scalarreduceDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519ScalarReduceStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.ScalarReduceImage.RISCV64.instructions) s off := by
  exact ed25519scalarreduceDecodePart0 s profile off h

#print axioms ed25519scalarreduceDecodeStartsComplete
#print axioms ed25519scalarreduceDecodeAtStarts

end Crypto.RISCV64.SailPort
