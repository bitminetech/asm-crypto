import Proofs.RISCV64.Generated.SailBlsFp12MulLineStandardDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp12MulLineStandardDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFp12MulLineStandardDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFp12MulLineStandardDecode.Part3
import Proofs.RISCV64.Generated.SailBlsFp12MulLineStandardDecode.Part4
import Proofs.RISCV64.Generated.SailBlsFp12MulLineStandardDecode.Part5
import Proofs.RISCV64.Generated.SailBlsFp12MulLineStandardDecode.Part6
import Proofs.RISCV64.Generated.SailBlsFp12MulLineStandardDecode.Part7
import Proofs.RISCV64.Generated.SailBlsFp12MulLineStandardDecode.Part8
import Proofs.RISCV64.Generated.SailBlsFp12MulLineStandardDecode.Part9
import Proofs.RISCV64.Generated.SailBlsFp12MulLineStandardDecode.Part10

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp12MulLineStandardStarts : List Nat := blsfp12mullinestandardDecodeStarts0 ++ (blsfp12mullinestandardDecodeStarts1 ++ (blsfp12mullinestandardDecodeStarts2 ++ (blsfp12mullinestandardDecodeStarts3 ++ (blsfp12mullinestandardDecodeStarts4 ++ (blsfp12mullinestandardDecodeStarts5 ++ (blsfp12mullinestandardDecodeStarts6 ++ (blsfp12mullinestandardDecodeStarts7 ++ (blsfp12mullinestandardDecodeStarts8 ++ (blsfp12mullinestandardDecodeStarts9 ++ (blsfp12mullinestandardDecodeStarts10))))))))))

theorem blsfp12mullinestandardDecodeStartsComplete : some (List.range Crypto.BlsFp12MulLineStandard.riscvInstructions.length) = some checkedBlsFp12MulLineStandardStarts := by
  decide +kernel

theorem blsfp12mullinestandardDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp12MulLineStandardStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12MulLineStandard.riscvInstructions) s off := by
  simp only [checkedBlsFp12MulLineStandardStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
  · exact blsfp12mullinestandardDecodePart0 s profile off h0
  · exact blsfp12mullinestandardDecodePart1 s profile off h1
  · exact blsfp12mullinestandardDecodePart2 s profile off h2
  · exact blsfp12mullinestandardDecodePart3 s profile off h3
  · exact blsfp12mullinestandardDecodePart4 s profile off h4
  · exact blsfp12mullinestandardDecodePart5 s profile off h5
  · exact blsfp12mullinestandardDecodePart6 s profile off h6
  · exact blsfp12mullinestandardDecodePart7 s profile off h7
  · exact blsfp12mullinestandardDecodePart8 s profile off h8
  · exact blsfp12mullinestandardDecodePart9 s profile off h9
  · exact blsfp12mullinestandardDecodePart10 s profile off h10

#print axioms blsfp12mullinestandardDecodeStartsComplete
#print axioms blsfp12mullinestandardDecodeAtStarts

end Crypto.RISCV64.SailPort
