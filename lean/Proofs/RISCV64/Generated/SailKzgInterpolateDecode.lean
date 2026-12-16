import Proofs.RISCV64.Generated.SailKzgInterpolateDecode.Part0
import Proofs.RISCV64.Generated.SailKzgInterpolateDecode.Part1
import Proofs.RISCV64.Generated.SailKzgInterpolateDecode.Part2
import Proofs.RISCV64.Generated.SailKzgInterpolateDecode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgInterpolateStarts : List Nat := kzginterpolateDecodeStarts0 ++ (kzginterpolateDecodeStarts1 ++ (kzginterpolateDecodeStarts2 ++ (kzginterpolateDecodeStarts3)))

theorem kzginterpolateDecodeStartsComplete : some (List.range Crypto.Kzg.Interpolate.riscvInstructions.length) = some checkedKzgInterpolateStarts := by
  decide +kernel

theorem kzginterpolateDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgInterpolateStarts) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.Interpolate.riscvInstructions) s off := by
  simp only [checkedKzgInterpolateStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact kzginterpolateDecodePart0 s profile off h0
  · exact kzginterpolateDecodePart1 s profile off h1
  · exact kzginterpolateDecodePart2 s profile off h2
  · exact kzginterpolateDecodePart3 s profile off h3

#print axioms kzginterpolateDecodeStartsComplete
#print axioms kzginterpolateDecodeAtStarts

end Crypto.RISCV64.SailPort
