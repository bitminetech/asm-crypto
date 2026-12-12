import Proofs.RISCV64.Generated.SailKzgBitReversalDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgBitReversalStarts : List Nat := kzgbitreversalDecodeStarts0

theorem kzgbitreversalDecodeStartsComplete : some (List.range Crypto.KzgBitReversal.riscvInstructions.length) = some checkedKzgBitReversalStarts := by
  decide +kernel

theorem kzgbitreversalDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgBitReversalStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s off := by
  exact kzgbitreversalDecodePart0 s profile off h

#print axioms kzgbitreversalDecodeStartsComplete
#print axioms kzgbitreversalDecodeAtStarts

end Crypto.RISCV64.SailPort
