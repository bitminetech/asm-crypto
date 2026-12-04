import Proofs.RISCV64.Generated.SailBlsFp2AddDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp2AddDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp2AddStarts : List Nat := blsfp2addDecodeStarts0 ++ (blsfp2addDecodeStarts1)

theorem blsfp2addDecodeStartsComplete : some (List.range Crypto.BlsFp2Add.riscvInstructions.length) = some checkedBlsFp2AddStarts := by
  decide +kernel

theorem blsfp2addDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp2AddStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp2Add.riscvInstructions) s off := by
  simp only [checkedBlsFp2AddStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact blsfp2addDecodePart0 s profile off h0
  · exact blsfp2addDecodePart1 s profile off h1

#print axioms blsfp2addDecodeStartsComplete
#print axioms blsfp2addDecodeAtStarts

end Crypto.RISCV64.SailPort
