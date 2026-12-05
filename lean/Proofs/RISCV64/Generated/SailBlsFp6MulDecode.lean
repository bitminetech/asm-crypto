import Proofs.RISCV64.Generated.SailBlsFp6MulDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp6MulDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFp6MulDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFp6MulDecode.Part3
import Proofs.RISCV64.Generated.SailBlsFp6MulDecode.Part4
import Proofs.RISCV64.Generated.SailBlsFp6MulDecode.Part5
import Proofs.RISCV64.Generated.SailBlsFp6MulDecode.Part6

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp6MulStarts : List Nat := blsfp6mulDecodeStarts0 ++ (blsfp6mulDecodeStarts1 ++ (blsfp6mulDecodeStarts2 ++ (blsfp6mulDecodeStarts3 ++ (blsfp6mulDecodeStarts4 ++ (blsfp6mulDecodeStarts5 ++ (blsfp6mulDecodeStarts6))))))

theorem blsfp6mulDecodeStartsComplete : some (List.range Crypto.BlsFp6Mul.riscvInstructions.length) = some checkedBlsFp6MulStarts := by
  decide +kernel

theorem blsfp6mulDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp6MulStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6Mul.riscvInstructions) s off := by
  simp only [checkedBlsFp6MulStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · exact blsfp6mulDecodePart0 s profile off h0
  · exact blsfp6mulDecodePart1 s profile off h1
  · exact blsfp6mulDecodePart2 s profile off h2
  · exact blsfp6mulDecodePart3 s profile off h3
  · exact blsfp6mulDecodePart4 s profile off h4
  · exact blsfp6mulDecodePart5 s profile off h5
  · exact blsfp6mulDecodePart6 s profile off h6

#print axioms blsfp6mulDecodeStartsComplete
#print axioms blsfp6mulDecodeAtStarts

end Crypto.RISCV64.SailPort
