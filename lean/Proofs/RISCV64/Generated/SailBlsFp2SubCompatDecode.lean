import Proofs.RISCV64.Generated.SailBlsFp2SubCompatDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp2SubCompatDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp2SubCompatStarts : List Nat := blsfp2subcompatDecodeStarts0 ++ (blsfp2subcompatDecodeStarts1)

theorem blsfp2subcompatDecodeStartsComplete : some (List.range Crypto.BlsFp2SubCompat.riscvInstructions.length) = some checkedBlsFp2SubCompatStarts := by
  decide +kernel

theorem blsfp2subcompatDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp2SubCompatStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp2SubCompat.riscvInstructions) s off := by
  simp only [checkedBlsFp2SubCompatStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact blsfp2subcompatDecodePart0 s profile off h0
  · exact blsfp2subcompatDecodePart1 s profile off h1

#print axioms blsfp2subcompatDecodeStartsComplete
#print axioms blsfp2subcompatDecodeAtStarts

end Crypto.RISCV64.SailPort
