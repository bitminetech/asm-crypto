import Proofs.RISCV64.Generated.SailBlsFp2NegLegacyDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp2NegLegacyDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFp2NegLegacyDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp2NegLegacyStarts : List Nat := blsfp2neglegacyDecodeStarts0 ++ (blsfp2neglegacyDecodeStarts1 ++ (blsfp2neglegacyDecodeStarts2))

theorem blsfp2neglegacyDecodeStartsComplete : some (List.range Crypto.BlsFp2NegLegacy.riscvInstructions.length) = some checkedBlsFp2NegLegacyStarts := by
  decide +kernel

theorem blsfp2neglegacyDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp2NegLegacyStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp2NegLegacy.riscvInstructions) s off := by
  simp only [checkedBlsFp2NegLegacyStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact blsfp2neglegacyDecodePart0 s profile off h0
  · exact blsfp2neglegacyDecodePart1 s profile off h1
  · exact blsfp2neglegacyDecodePart2 s profile off h2

#print axioms blsfp2neglegacyDecodeStartsComplete
#print axioms blsfp2neglegacyDecodeAtStarts

end Crypto.RISCV64.SailPort
