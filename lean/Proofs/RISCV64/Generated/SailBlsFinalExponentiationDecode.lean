import Proofs.RISCV64.Generated.SailBlsFinalExponentiationDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFinalExponentiationDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFinalExponentiationDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFinalExponentiationDecode.Part3
import Proofs.RISCV64.Generated.SailBlsFinalExponentiationDecode.Part4
import Proofs.RISCV64.Generated.SailBlsFinalExponentiationDecode.Part5
import Proofs.RISCV64.Generated.SailBlsFinalExponentiationDecode.Part6

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFinalExponentiationStarts : List Nat := blsfinalexponentiationDecodeStarts0 ++ (blsfinalexponentiationDecodeStarts1 ++ (blsfinalexponentiationDecodeStarts2 ++ (blsfinalexponentiationDecodeStarts3 ++ (blsfinalexponentiationDecodeStarts4 ++ (blsfinalexponentiationDecodeStarts5 ++ (blsfinalexponentiationDecodeStarts6))))))

theorem blsfinalexponentiationDecodeStartsComplete : some (List.range Crypto.BlsFinalExponentiation.riscvInstructions.length) = some checkedBlsFinalExponentiationStarts := by
  decide +kernel

theorem blsfinalexponentiationDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFinalExponentiationStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFinalExponentiation.riscvInstructions) s off := by
  simp only [checkedBlsFinalExponentiationStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · exact blsfinalexponentiationDecodePart0 s profile off h0
  · exact blsfinalexponentiationDecodePart1 s profile off h1
  · exact blsfinalexponentiationDecodePart2 s profile off h2
  · exact blsfinalexponentiationDecodePart3 s profile off h3
  · exact blsfinalexponentiationDecodePart4 s profile off h4
  · exact blsfinalexponentiationDecodePart5 s profile off h5
  · exact blsfinalexponentiationDecodePart6 s profile off h6

#print axioms blsfinalexponentiationDecodeStartsComplete
#print axioms blsfinalexponentiationDecodeAtStarts

end Crypto.RISCV64.SailPort
