import Proofs.RISCV64.Generated.SailBlsFp12MulLineDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp12MulLineDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFp12MulLineDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFp12MulLineDecode.Part3
import Proofs.RISCV64.Generated.SailBlsFp12MulLineDecode.Part4
import Proofs.RISCV64.Generated.SailBlsFp12MulLineDecode.Part5
import Proofs.RISCV64.Generated.SailBlsFp12MulLineDecode.Part6
import Proofs.RISCV64.Generated.SailBlsFp12MulLineDecode.Part7
import Proofs.RISCV64.Generated.SailBlsFp12MulLineDecode.Part8

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp12MulLineStarts : List Nat := blsfp12mullineDecodeStarts0 ++ (blsfp12mullineDecodeStarts1 ++ (blsfp12mullineDecodeStarts2 ++ (blsfp12mullineDecodeStarts3 ++ (blsfp12mullineDecodeStarts4 ++ (blsfp12mullineDecodeStarts5 ++ (blsfp12mullineDecodeStarts6 ++ (blsfp12mullineDecodeStarts7 ++ (blsfp12mullineDecodeStarts8))))))))

theorem blsfp12mullineDecodeStartsComplete : some (List.range Crypto.BlsFp12MulLine.riscvInstructions.length) = some checkedBlsFp12MulLineStarts := by
  decide +kernel

theorem blsfp12mullineDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp12MulLineStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLine.riscvInstructions) s off := by
  simp only [checkedBlsFp12MulLineStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact blsfp12mullineDecodePart0 s profile off h0
  · exact blsfp12mullineDecodePart1 s profile off h1
  · exact blsfp12mullineDecodePart2 s profile off h2
  · exact blsfp12mullineDecodePart3 s profile off h3
  · exact blsfp12mullineDecodePart4 s profile off h4
  · exact blsfp12mullineDecodePart5 s profile off h5
  · exact blsfp12mullineDecodePart6 s profile off h6
  · exact blsfp12mullineDecodePart7 s profile off h7
  · exact blsfp12mullineDecodePart8 s profile off h8

#print axioms blsfp12mullineDecodeStartsComplete
#print axioms blsfp12mullineDecodeAtStarts

end Crypto.RISCV64.SailPort
