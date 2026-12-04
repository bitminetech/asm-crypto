import Proofs.RISCV64.Generated.SailBlsFp2MulNrDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp2MulNrDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFp2MulNrDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp2MulNrStarts : List Nat := blsfp2mulnrDecodeStarts0 ++ (blsfp2mulnrDecodeStarts1 ++ (blsfp2mulnrDecodeStarts2))

theorem blsfp2mulnrDecodeStartsComplete : some (List.range Crypto.BlsFp2MulNr.riscvInstructions.length) = some checkedBlsFp2MulNrStarts := by
  decide +kernel

theorem blsfp2mulnrDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp2MulNrStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp2MulNr.riscvInstructions) s off := by
  simp only [checkedBlsFp2MulNrStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact blsfp2mulnrDecodePart0 s profile off h0
  · exact blsfp2mulnrDecodePart1 s profile off h1
  · exact blsfp2mulnrDecodePart2 s profile off h2

#print axioms blsfp2mulnrDecodeStartsComplete
#print axioms blsfp2mulnrDecodeAtStarts

end Crypto.RISCV64.SailPort
