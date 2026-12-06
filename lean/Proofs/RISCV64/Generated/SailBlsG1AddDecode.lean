import Proofs.RISCV64.Generated.SailBlsG1AddDecode.Part0
import Proofs.RISCV64.Generated.SailBlsG1AddDecode.Part1
import Proofs.RISCV64.Generated.SailBlsG1AddDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsG1AddStarts : List Nat := blsg1addDecodeStarts0 ++ (blsg1addDecodeStarts1 ++ (blsg1addDecodeStarts2))

theorem blsg1addDecodeStartsComplete : some (List.range Crypto.BlsG1Add.riscvInstructions.length) = some checkedBlsG1AddStarts := by
  decide +kernel

theorem blsg1addDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsG1AddStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsG1Add.riscvInstructions) s off := by
  simp only [checkedBlsG1AddStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact blsg1addDecodePart0 s profile off h0
  · exact blsg1addDecodePart1 s profile off h1
  · exact blsg1addDecodePart2 s profile off h2

#print axioms blsg1addDecodeStartsComplete
#print axioms blsg1addDecodeAtStarts

end Crypto.RISCV64.SailPort
