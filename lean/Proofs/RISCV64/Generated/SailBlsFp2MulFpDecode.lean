import Proofs.RISCV64.Generated.SailBlsFp2MulFpDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp2MulFpDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp2MulFpStarts : List Nat := blsfp2mulfpDecodeStarts0 ++ (blsfp2mulfpDecodeStarts1)

theorem blsfp2mulfpDecodeStartsComplete : some (List.range Crypto.BlsFp2MulFp.riscvInstructions.length) = some checkedBlsFp2MulFpStarts := by
  decide +kernel

theorem blsfp2mulfpDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp2MulFpStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp2MulFp.riscvInstructions) s off := by
  simp only [checkedBlsFp2MulFpStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact blsfp2mulfpDecodePart0 s profile off h0
  · exact blsfp2mulfpDecodePart1 s profile off h1

#print axioms blsfp2mulfpDecodeStartsComplete
#print axioms blsfp2mulfpDecodeAtStarts

end Crypto.RISCV64.SailPort
