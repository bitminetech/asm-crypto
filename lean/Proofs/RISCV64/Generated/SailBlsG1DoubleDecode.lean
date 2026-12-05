import Proofs.RISCV64.Generated.SailBlsG1DoubleDecode.Part0
import Proofs.RISCV64.Generated.SailBlsG1DoubleDecode.Part1
import Proofs.RISCV64.Generated.SailBlsG1DoubleDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsG1DoubleStarts : List Nat := blsg1doubleDecodeStarts0 ++ (blsg1doubleDecodeStarts1 ++ (blsg1doubleDecodeStarts2))

theorem blsg1doubleDecodeStartsComplete : some (List.range Crypto.BlsG1Double.riscvInstructions.length) = some checkedBlsG1DoubleStarts := by
  decide +kernel

theorem blsg1doubleDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsG1DoubleStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsG1Double.riscvInstructions) s off := by
  simp only [checkedBlsG1DoubleStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact blsg1doubleDecodePart0 s profile off h0
  · exact blsg1doubleDecodePart1 s profile off h1
  · exact blsg1doubleDecodePart2 s profile off h2

#print axioms blsg1doubleDecodeStartsComplete
#print axioms blsg1doubleDecodeAtStarts

end Crypto.RISCV64.SailPort
