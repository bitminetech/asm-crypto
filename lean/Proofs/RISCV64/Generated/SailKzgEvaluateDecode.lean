import Proofs.RISCV64.Generated.SailKzgEvaluateDecode.Part0
import Proofs.RISCV64.Generated.SailKzgEvaluateDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgEvaluateStarts : List Nat := kzgevaluateDecodeStarts0 ++ (kzgevaluateDecodeStarts1)

theorem kzgevaluateDecodeStartsComplete : some (List.range Crypto.Kzg.Evaluate.Image.riscvInstructions.length) = some checkedKzgEvaluateStarts := by
  decide +kernel

theorem kzgevaluateDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgEvaluateStarts) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.P256.PointMul.RISCV64.decodeChunk Crypto.Kzg.Evaluate.Image.riscvInstructions) s off := by
  simp only [checkedKzgEvaluateStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact kzgevaluateDecodePart0 s profile off h0
  · exact kzgevaluateDecodePart1 s profile off h1

#print axioms kzgevaluateDecodeStartsComplete
#print axioms kzgevaluateDecodeAtStarts

end Crypto.RISCV64.SailPort
