import Proofs.RISCV64.Generated.SailBlsG2AddDecode.Part0
import Proofs.RISCV64.Generated.SailBlsG2AddDecode.Part1
import Proofs.RISCV64.Generated.SailBlsG2AddDecode.Part2
import Proofs.RISCV64.Generated.SailBlsG2AddDecode.Part3
import Proofs.RISCV64.Generated.SailBlsG2AddDecode.Part4

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsG2AddStarts : List Nat := blsg2addDecodeStarts0 ++ (blsg2addDecodeStarts1 ++ (blsg2addDecodeStarts2 ++ (blsg2addDecodeStarts3 ++ (blsg2addDecodeStarts4))))

theorem blsg2addDecodeStartsComplete : some (List.range Crypto.BlsG2Add.riscvInstructions.length) = some checkedBlsG2AddStarts := by
  decide +kernel

theorem blsg2addDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsG2AddStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsG2Add.riscvInstructions) s off := by
  simp only [checkedBlsG2AddStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4
  · exact blsg2addDecodePart0 s profile off h0
  · exact blsg2addDecodePart1 s profile off h1
  · exact blsg2addDecodePart2 s profile off h2
  · exact blsg2addDecodePart3 s profile off h3
  · exact blsg2addDecodePart4 s profile off h4

#print axioms blsg2addDecodeStartsComplete
#print axioms blsg2addDecodeAtStarts

end Crypto.RISCV64.SailPort
