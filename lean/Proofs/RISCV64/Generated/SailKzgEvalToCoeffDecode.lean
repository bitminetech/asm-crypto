import Proofs.RISCV64.Generated.SailKzgEvalToCoeffDecode.Part0
import Proofs.RISCV64.Generated.SailKzgEvalToCoeffDecode.Part1
import Proofs.RISCV64.Generated.SailKzgEvalToCoeffDecode.Part2
import Proofs.RISCV64.Generated.SailKzgEvalToCoeffDecode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgEvalToCoeffStarts : List Nat := kzgevaltocoeffDecodeStarts0 ++ (kzgevaltocoeffDecodeStarts1 ++ (kzgevaltocoeffDecodeStarts2 ++ (kzgevaltocoeffDecodeStarts3)))

theorem kzgevaltocoeffDecodeStartsComplete : some (List.range Crypto.Kzg.EvalToCoeff.riscvInstructions.length) = some checkedKzgEvalToCoeffStarts := by
  decide +kernel

theorem kzgevaltocoeffDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgEvalToCoeffStarts) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.EvalToCoeff.riscvInstructions) s off := by
  simp only [checkedKzgEvalToCoeffStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact kzgevaltocoeffDecodePart0 s profile off h0
  · exact kzgevaltocoeffDecodePart1 s profile off h1
  · exact kzgevaltocoeffDecodePart2 s profile off h2
  · exact kzgevaltocoeffDecodePart3 s profile off h3

#print axioms kzgevaltocoeffDecodeStartsComplete
#print axioms kzgevaltocoeffDecodeAtStarts

end Crypto.RISCV64.SailPort
