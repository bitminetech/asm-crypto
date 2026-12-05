import Proofs.RISCV64.Generated.SailBlsFp12MulDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp12MulDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFp12MulDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFp12MulDecode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp12MulStarts : List Nat := blsfp12mulDecodeStarts0 ++ (blsfp12mulDecodeStarts1 ++ (blsfp12mulDecodeStarts2 ++ (blsfp12mulDecodeStarts3)))

theorem blsfp12mulDecodeStartsComplete : some (List.range Crypto.BlsFp12Mul.riscvInstructions.length) = some checkedBlsFp12MulStarts := by
  decide +kernel

theorem blsfp12mulDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp12MulStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12Mul.riscvInstructions) s off := by
  simp only [checkedBlsFp12MulStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact blsfp12mulDecodePart0 s profile off h0
  · exact blsfp12mulDecodePart1 s profile off h1
  · exact blsfp12mulDecodePart2 s profile off h2
  · exact blsfp12mulDecodePart3 s profile off h3

#print axioms blsfp12mulDecodeStartsComplete
#print axioms blsfp12mulDecodeAtStarts

end Crypto.RISCV64.SailPort
