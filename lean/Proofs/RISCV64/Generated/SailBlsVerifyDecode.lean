import Proofs.RISCV64.Generated.SailBlsVerifyDecode.Part0
import Proofs.RISCV64.Generated.SailBlsVerifyDecode.Part1
import Proofs.RISCV64.Generated.SailBlsVerifyDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsVerifyStarts : List Nat := blsverifyDecodeStarts0 ++ (blsverifyDecodeStarts1 ++ (blsverifyDecodeStarts2))

theorem blsverifyDecodeStartsComplete : some (List.range Crypto.BlsVerify.Image.riscvInstructions.length) = some checkedBlsVerifyStarts := by
  decide +kernel

theorem blsverifyDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsVerifyStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsVerify.Image.riscvInstructions) s off := by
  simp only [checkedBlsVerifyStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact blsverifyDecodePart0 s profile off h0
  · exact blsverifyDecodePart1 s profile off h1
  · exact blsverifyDecodePart2 s profile off h2

#print axioms blsverifyDecodeStartsComplete
#print axioms blsverifyDecodeAtStarts

end Crypto.RISCV64.SailPort
