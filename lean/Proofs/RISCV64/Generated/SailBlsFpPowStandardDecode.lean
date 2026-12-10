import Proofs.RISCV64.Generated.SailBlsFpPowStandardDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFpPowStandardDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFpPowStandardDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFpPowStandardDecode.Part3
import Proofs.RISCV64.Generated.SailBlsFpPowStandardDecode.Part4
import Proofs.RISCV64.Generated.SailBlsFpPowStandardDecode.Part5
import Proofs.RISCV64.Generated.SailBlsFpPowStandardDecode.Part6
import Proofs.RISCV64.Generated.SailBlsFpPowStandardDecode.Part7

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFpPowStandardStarts : List Nat := blsfppowstandardDecodeStarts0 ++ (blsfppowstandardDecodeStarts1 ++ (blsfppowstandardDecodeStarts2 ++ (blsfppowstandardDecodeStarts3 ++ (blsfppowstandardDecodeStarts4 ++ (blsfppowstandardDecodeStarts5 ++ (blsfppowstandardDecodeStarts6 ++ (blsfppowstandardDecodeStarts7)))))))

theorem blsfppowstandardDecodeStartsComplete : some (List.range Crypto.BlsFpPow.Standard.riscvInstructions.length) = some checkedBlsFpPowStandardStarts := by
  decide +kernel

theorem blsfppowstandardDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFpPowStandardStarts) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.Standard.decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions) s off := by
  simp only [checkedBlsFpPowStandardStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact blsfppowstandardDecodePart0 s profile off h0
  · exact blsfppowstandardDecodePart1 s profile off h1
  · exact blsfppowstandardDecodePart2 s profile off h2
  · exact blsfppowstandardDecodePart3 s profile off h3
  · exact blsfppowstandardDecodePart4 s profile off h4
  · exact blsfppowstandardDecodePart5 s profile off h5
  · exact blsfppowstandardDecodePart6 s profile off h6
  · exact blsfppowstandardDecodePart7 s profile off h7

#print axioms blsfppowstandardDecodeStartsComplete
#print axioms blsfppowstandardDecodeAtStarts

end Crypto.RISCV64.SailPort
