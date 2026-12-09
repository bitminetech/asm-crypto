import Proofs.RISCV64.Generated.SailBlsFpNegStandardDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFpNegStandardDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFpNegStandardDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFpNegStandardStarts : List Nat := blsfpnegstandardDecodeStarts0 ++ (blsfpnegstandardDecodeStarts1 ++ (blsfpnegstandardDecodeStarts2))

theorem blsfpnegstandardDecodeStartsComplete : some (List.range Crypto.BlsFpNeg.StandardImage.riscvInstructions.length) = some checkedBlsFpNegStandardStarts := by
  decide +kernel

theorem blsfpnegstandardDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFpNegStandardStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFpNeg.StandardImage.riscvInstructions) s off := by
  simp only [checkedBlsFpNegStandardStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact blsfpnegstandardDecodePart0 s profile off h0
  · exact blsfpnegstandardDecodePart1 s profile off h1
  · exact blsfpnegstandardDecodePart2 s profile off h2

#print axioms blsfpnegstandardDecodeStartsComplete
#print axioms blsfpnegstandardDecodeAtStarts

end Crypto.RISCV64.SailPort
