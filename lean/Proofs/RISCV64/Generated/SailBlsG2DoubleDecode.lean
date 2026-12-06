import Proofs.RISCV64.Generated.SailBlsG2DoubleDecode.Part0
import Proofs.RISCV64.Generated.SailBlsG2DoubleDecode.Part1
import Proofs.RISCV64.Generated.SailBlsG2DoubleDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsG2DoubleStarts : List Nat := blsg2doubleDecodeStarts0 ++ (blsg2doubleDecodeStarts1 ++ (blsg2doubleDecodeStarts2))

theorem blsg2doubleDecodeStartsComplete : some (List.range Crypto.BlsG2Double.riscvInstructions.length) = some checkedBlsG2DoubleStarts := by
  decide +kernel

theorem blsg2doubleDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsG2DoubleStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsG2Double.riscvInstructions) s off := by
  simp only [checkedBlsG2DoubleStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact blsg2doubleDecodePart0 s profile off h0
  · exact blsg2doubleDecodePart1 s profile off h1
  · exact blsg2doubleDecodePart2 s profile off h2

#print axioms blsg2doubleDecodeStartsComplete
#print axioms blsg2doubleDecodeAtStarts

end Crypto.RISCV64.SailPort
