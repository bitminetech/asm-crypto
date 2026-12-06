import Proofs.RISCV64.Generated.SailKzgShiftValsDecode.Part0
import Proofs.RISCV64.Generated.SailKzgShiftValsDecode.Part1
import Proofs.RISCV64.Generated.SailKzgShiftValsDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgShiftValsStarts : List Nat := kzgshiftvalsDecodeStarts0 ++ (kzgshiftvalsDecodeStarts1 ++ (kzgshiftvalsDecodeStarts2))

theorem kzgshiftvalsDecodeStartsComplete : some (List.range Crypto.Kzg.ShiftVals.riscvInstructions.length) = some checkedKzgShiftValsStarts := by
  decide +kernel

theorem kzgshiftvalsDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgShiftValsStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.ShiftVals.riscvInstructions) s off := by
  simp only [checkedKzgShiftValsStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact kzgshiftvalsDecodePart0 s profile off h0
  · exact kzgshiftvalsDecodePart1 s profile off h1
  · exact kzgshiftvalsDecodePart2 s profile off h2

#print axioms kzgshiftvalsDecodeStartsComplete
#print axioms kzgshiftvalsDecodeAtStarts

end Crypto.RISCV64.SailPort
