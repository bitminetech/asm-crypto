import Proofs.RISCV64.Generated.SailBlsFpPowDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFpPowDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFpPowDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFpPowDecode.Part3
import Proofs.RISCV64.Generated.SailBlsFpPowDecode.Part4
import Proofs.RISCV64.Generated.SailBlsFpPowDecode.Part5
import Proofs.RISCV64.Generated.SailBlsFpPowDecode.Part6

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFpPowStarts : List Nat := blsfppowDecodeStarts0 ++ (blsfppowDecodeStarts1 ++ (blsfppowDecodeStarts2 ++ (blsfppowDecodeStarts3 ++ (blsfppowDecodeStarts4 ++ (blsfppowDecodeStarts5 ++ (blsfppowDecodeStarts6))))))

theorem blsfppowDecodeStartsComplete : some (List.range Crypto.BlsFpPow.riscvInstructions.length) = some checkedBlsFpPowStarts := by
  decide +kernel

theorem blsfppowDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFpPowStarts) : (ChunkImageDecodeAt Crypto.BlsFpPow.RISCV64.project Crypto.BlsFpPow.RISCV64.decodeChunk Crypto.BlsFpPow.riscvInstructions) s off := by
  simp only [checkedBlsFpPowStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · exact blsfppowDecodePart0 s profile off h0
  · exact blsfppowDecodePart1 s profile off h1
  · exact blsfppowDecodePart2 s profile off h2
  · exact blsfppowDecodePart3 s profile off h3
  · exact blsfppowDecodePart4 s profile off h4
  · exact blsfppowDecodePart5 s profile off h5
  · exact blsfppowDecodePart6 s profile off h6

#print axioms blsfppowDecodeStartsComplete
#print axioms blsfppowDecodeAtStarts

end Crypto.RISCV64.SailPort
