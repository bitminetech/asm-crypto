import Proofs.RISCV64.Generated.SailBlsG1InSubgroupDecode.Part0
import Proofs.RISCV64.Generated.SailBlsG1InSubgroupDecode.Part1
import Proofs.RISCV64.Generated.SailBlsG1InSubgroupDecode.Part2
import Proofs.RISCV64.Generated.SailBlsG1InSubgroupDecode.Part3
import Proofs.RISCV64.Generated.SailBlsG1InSubgroupDecode.Part4
import Proofs.RISCV64.Generated.SailBlsG1InSubgroupDecode.Part5
import Proofs.RISCV64.Generated.SailBlsG1InSubgroupDecode.Part6

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsG1InSubgroupStarts : List Nat := blsg1insubgroupDecodeStarts0 ++ (blsg1insubgroupDecodeStarts1 ++ (blsg1insubgroupDecodeStarts2 ++ (blsg1insubgroupDecodeStarts3 ++ (blsg1insubgroupDecodeStarts4 ++ (blsg1insubgroupDecodeStarts5 ++ (blsg1insubgroupDecodeStarts6))))))

theorem blsg1insubgroupDecodeStartsComplete : some (List.range Crypto.BlsG1InSubgroup.Image.riscvInstructions.length) = some checkedBlsG1InSubgroupStarts := by
  decide +kernel

theorem blsg1insubgroupDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsG1InSubgroupStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsG1InSubgroup.Image.riscvInstructions) s off := by
  simp only [checkedBlsG1InSubgroupStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · exact blsg1insubgroupDecodePart0 s profile off h0
  · exact blsg1insubgroupDecodePart1 s profile off h1
  · exact blsg1insubgroupDecodePart2 s profile off h2
  · exact blsg1insubgroupDecodePart3 s profile off h3
  · exact blsg1insubgroupDecodePart4 s profile off h4
  · exact blsg1insubgroupDecodePart5 s profile off h5
  · exact blsg1insubgroupDecodePart6 s profile off h6

#print axioms blsg1insubgroupDecodeStartsComplete
#print axioms blsg1insubgroupDecodeAtStarts

end Crypto.RISCV64.SailPort
