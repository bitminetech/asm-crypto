import Proofs.RISCV64.Generated.SailBlsFastVerifyDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFastVerifyDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFastVerifyDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFastVerifyStarts : List Nat := blsfastverifyDecodeStarts0 ++ (blsfastverifyDecodeStarts1 ++ (blsfastverifyDecodeStarts2))

theorem blsfastverifyDecodeStartsComplete : some (List.range Crypto.BlsFastVerify.Image.riscvInstructions.length) = some checkedBlsFastVerifyStarts := by
  decide +kernel

theorem blsfastverifyDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFastVerifyStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastVerify.Image.riscvInstructions) s off := by
  simp only [checkedBlsFastVerifyStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact blsfastverifyDecodePart0 s profile off h0
  · exact blsfastverifyDecodePart1 s profile off h1
  · exact blsfastverifyDecodePart2 s profile off h2

#print axioms blsfastverifyDecodeStartsComplete
#print axioms blsfastverifyDecodeAtStarts

end Crypto.RISCV64.SailPort
