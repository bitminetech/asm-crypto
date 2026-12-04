import Proofs.RISCV64.Generated.SailBlsFp2NegLeafDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp2NegLeafDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFp2NegLeafDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFp2NegLeafDecode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp2NegLeafStarts : List Nat := blsfp2negleafDecodeStarts0 ++ (blsfp2negleafDecodeStarts1 ++ (blsfp2negleafDecodeStarts2 ++ (blsfp2negleafDecodeStarts3)))

theorem blsfp2negleafDecodeStartsComplete : some (List.range Crypto.BlsFpNeg.riscvInstructions.length) = some checkedBlsFp2NegLeafStarts := by
  decide +kernel

theorem blsfp2negleafDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp2NegLeafStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpNeg.riscvInstructions) s off := by
  simp only [checkedBlsFp2NegLeafStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact blsfp2negleafDecodePart0 s profile off h0
  · exact blsfp2negleafDecodePart1 s profile off h1
  · exact blsfp2negleafDecodePart2 s profile off h2
  · exact blsfp2negleafDecodePart3 s profile off h3

#print axioms blsfp2negleafDecodeStartsComplete
#print axioms blsfp2negleafDecodeAtStarts

end Crypto.RISCV64.SailPort
