import Proofs.RISCV64.Generated.SailBlsFp2SqrtDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp2SqrtDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFp2SqrtDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFp2SqrtDecode.Part3
import Proofs.RISCV64.Generated.SailBlsFp2SqrtDecode.Part4
import Proofs.RISCV64.Generated.SailBlsFp2SqrtDecode.Part5
import Proofs.RISCV64.Generated.SailBlsFp2SqrtDecode.Part6
import Proofs.RISCV64.Generated.SailBlsFp2SqrtDecode.Part7
import Proofs.RISCV64.Generated.SailBlsFp2SqrtDecode.Part8

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp2SqrtStarts : List Nat := blsfp2sqrtDecodeStarts0 ++ (blsfp2sqrtDecodeStarts1 ++ (blsfp2sqrtDecodeStarts2 ++ (blsfp2sqrtDecodeStarts3 ++ (blsfp2sqrtDecodeStarts4 ++ (blsfp2sqrtDecodeStarts5 ++ (blsfp2sqrtDecodeStarts6 ++ (blsfp2sqrtDecodeStarts7 ++ (blsfp2sqrtDecodeStarts8))))))))

theorem blsfp2sqrtDecodeStartsComplete : some (List.range Crypto.BlsFp2Sqrt.riscvInstructions.length) = some checkedBlsFp2SqrtStarts := by
  decide +kernel

theorem blsfp2sqrtDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp2SqrtStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp2Sqrt.riscvInstructions) s off := by
  simp only [checkedBlsFp2SqrtStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact blsfp2sqrtDecodePart0 s profile off h0
  · exact blsfp2sqrtDecodePart1 s profile off h1
  · exact blsfp2sqrtDecodePart2 s profile off h2
  · exact blsfp2sqrtDecodePart3 s profile off h3
  · exact blsfp2sqrtDecodePart4 s profile off h4
  · exact blsfp2sqrtDecodePart5 s profile off h5
  · exact blsfp2sqrtDecodePart6 s profile off h6
  · exact blsfp2sqrtDecodePart7 s profile off h7
  · exact blsfp2sqrtDecodePart8 s profile off h8

#print axioms blsfp2sqrtDecodeStartsComplete
#print axioms blsfp2sqrtDecodeAtStarts

end Crypto.RISCV64.SailPort
