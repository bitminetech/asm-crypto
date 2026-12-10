import Proofs.RISCV64.Generated.SailBlsFpSqrtStandardDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFpSqrtStandardDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFpSqrtStandardDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFpSqrtStandardDecode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFpSqrtStandardStarts : List Nat := blsfpsqrtstandardDecodeStarts0 ++ (blsfpsqrtstandardDecodeStarts1 ++ (blsfpsqrtstandardDecodeStarts2 ++ (blsfpsqrtstandardDecodeStarts3)))

theorem blsfpsqrtstandardDecodeStartsComplete : some (List.range Crypto.BlsFpSqrt.Standard.riscvInstructions.length) = some checkedBlsFpSqrtStandardStarts := by
  decide +kernel

theorem blsfpsqrtstandardDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFpSqrtStandardStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpSqrt.Standard.riscvInstructions) s off := by
  simp only [checkedBlsFpSqrtStandardStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact blsfpsqrtstandardDecodePart0 s profile off h0
  · exact blsfpsqrtstandardDecodePart1 s profile off h1
  · exact blsfpsqrtstandardDecodePart2 s profile off h2
  · exact blsfpsqrtstandardDecodePart3 s profile off h3

#print axioms blsfpsqrtstandardDecodeStartsComplete
#print axioms blsfpsqrtstandardDecodeAtStarts

end Crypto.RISCV64.SailPort
