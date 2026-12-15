import Proofs.RISCV64.Generated.SailKzgBatchInverseDecode.Part0
import Proofs.RISCV64.Generated.SailKzgBatchInverseDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgBatchInverseStarts : List Nat := kzgbatchinverseDecodeStarts0 ++ (kzgbatchinverseDecodeStarts1)

theorem kzgbatchinverseDecodeStartsComplete : some (List.range Crypto.Kzg.BatchInverse.Image.riscvInstructions.length) = some checkedKzgBatchInverseStarts := by
  decide +kernel

theorem kzgbatchinverseDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgBatchInverseStarts) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.P256.PointMul.RISCV64.decodeChunk Crypto.Kzg.BatchInverse.Image.riscvInstructions) s off := by
  simp only [checkedKzgBatchInverseStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact kzgbatchinverseDecodePart0 s profile off h0
  · exact kzgbatchinverseDecodePart1 s profile off h1

#print axioms kzgbatchinverseDecodeStartsComplete
#print axioms kzgbatchinverseDecodeAtStarts

end Crypto.RISCV64.SailPort
