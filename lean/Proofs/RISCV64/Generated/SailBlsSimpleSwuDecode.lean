import Proofs.RISCV64.Generated.SailBlsSimpleSwuDecode.Part0
import Proofs.RISCV64.Generated.SailBlsSimpleSwuDecode.Part1
import Proofs.RISCV64.Generated.SailBlsSimpleSwuDecode.Part2
import Proofs.RISCV64.Generated.SailBlsSimpleSwuDecode.Part3
import Proofs.RISCV64.Generated.SailBlsSimpleSwuDecode.Part4
import Proofs.RISCV64.Generated.SailBlsSimpleSwuDecode.Part5
import Proofs.RISCV64.Generated.SailBlsSimpleSwuDecode.Part6
import Proofs.RISCV64.Generated.SailBlsSimpleSwuDecode.Part7
import Proofs.RISCV64.Generated.SailBlsSimpleSwuDecode.Part8

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsSimpleSwuStarts : List Nat := blssimpleswuDecodeStarts0 ++ (blssimpleswuDecodeStarts1 ++ (blssimpleswuDecodeStarts2 ++ (blssimpleswuDecodeStarts3 ++ (blssimpleswuDecodeStarts4 ++ (blssimpleswuDecodeStarts5 ++ (blssimpleswuDecodeStarts6 ++ (blssimpleswuDecodeStarts7 ++ (blssimpleswuDecodeStarts8))))))))

theorem blssimpleswuDecodeStartsComplete : some (List.range Crypto.BlsSwuG.riscvSwuParentInstructions.length) = some checkedBlsSimpleSwuStarts := by
  decide +kernel

theorem blssimpleswuDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsSimpleSwuStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsSwuG.riscvSwuParentInstructions) s off := by
  simp only [checkedBlsSimpleSwuStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact blssimpleswuDecodePart0 s profile off h0
  · exact blssimpleswuDecodePart1 s profile off h1
  · exact blssimpleswuDecodePart2 s profile off h2
  · exact blssimpleswuDecodePart3 s profile off h3
  · exact blssimpleswuDecodePart4 s profile off h4
  · exact blssimpleswuDecodePart5 s profile off h5
  · exact blssimpleswuDecodePart6 s profile off h6
  · exact blssimpleswuDecodePart7 s profile off h7
  · exact blssimpleswuDecodePart8 s profile off h8

#print axioms blssimpleswuDecodeStartsComplete
#print axioms blssimpleswuDecodeAtStarts

end Crypto.RISCV64.SailPort
