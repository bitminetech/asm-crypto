import Proofs.RISCV64.Generated.SailBlsFpSqrtDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFpSqrtDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFpSqrtDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFpSqrtDecode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFpSqrtStarts : List Nat := blsfpsqrtDecodeStarts0 ++ (blsfpsqrtDecodeStarts1 ++ (blsfpsqrtDecodeStarts2 ++ (blsfpsqrtDecodeStarts3)))

theorem blsfpsqrtDecodeStartsComplete : some (List.range Crypto.BlsFpSqrt.riscvInstructions.length) = some checkedBlsFpSqrtStarts := by
  decide +kernel

theorem blsfpsqrtDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFpSqrtStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpSqrt.riscvInstructions) s off := by
  simp only [checkedBlsFpSqrtStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact blsfpsqrtDecodePart0 s profile off h0
  · exact blsfpsqrtDecodePart1 s profile off h1
  · exact blsfpsqrtDecodePart2 s profile off h2
  · exact blsfpsqrtDecodePart3 s profile off h3

#print axioms blsfpsqrtDecodeStartsComplete
#print axioms blsfpsqrtDecodeAtStarts

end Crypto.RISCV64.SailPort
