import Proofs.RISCV64.Generated.SailBlsFp2MulNrCompatDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp2MulNrCompatDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFp2MulNrCompatDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp2MulNrCompatStarts : List Nat := blsfp2mulnrcompatDecodeStarts0 ++ (blsfp2mulnrcompatDecodeStarts1 ++ (blsfp2mulnrcompatDecodeStarts2))

theorem blsfp2mulnrcompatDecodeStartsComplete : some (List.range Crypto.BlsFp2MulNrCompat.riscvInstructions.length) = some checkedBlsFp2MulNrCompatStarts := by
  decide +kernel

theorem blsfp2mulnrcompatDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp2MulNrCompatStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp2MulNrCompat.riscvInstructions) s off := by
  simp only [checkedBlsFp2MulNrCompatStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact blsfp2mulnrcompatDecodePart0 s profile off h0
  · exact blsfp2mulnrcompatDecodePart1 s profile off h1
  · exact blsfp2mulnrcompatDecodePart2 s profile off h2

#print axioms blsfp2mulnrcompatDecodeStartsComplete
#print axioms blsfp2mulnrcompatDecodeAtStarts

end Crypto.RISCV64.SailPort
