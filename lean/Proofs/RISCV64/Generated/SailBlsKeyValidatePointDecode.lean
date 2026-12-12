import Proofs.RISCV64.Generated.SailBlsKeyValidatePointDecode.Part0
import Proofs.RISCV64.Generated.SailBlsKeyValidatePointDecode.Part1
import Proofs.RISCV64.Generated.SailBlsKeyValidatePointDecode.Part2
import Proofs.RISCV64.Generated.SailBlsKeyValidatePointDecode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsKeyValidatePointStarts : List Nat := blskeyvalidatepointDecodeStarts0 ++ (blskeyvalidatepointDecodeStarts1 ++ (blskeyvalidatepointDecodeStarts2 ++ (blskeyvalidatepointDecodeStarts3)))

theorem blskeyvalidatepointDecodeStartsComplete : some (List.range Crypto.BlsKeyValidatePoint.Image.riscvInstructions.length) = some checkedBlsKeyValidatePointStarts := by
  decide +kernel

theorem blskeyvalidatepointDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsKeyValidatePointStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidatePoint.Image.riscvInstructions) s off := by
  simp only [checkedBlsKeyValidatePointStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact blskeyvalidatepointDecodePart0 s profile off h0
  · exact blskeyvalidatepointDecodePart1 s profile off h1
  · exact blskeyvalidatepointDecodePart2 s profile off h2
  · exact blskeyvalidatepointDecodePart3 s profile off h3

#print axioms blskeyvalidatepointDecodeStartsComplete
#print axioms blskeyvalidatepointDecodeAtStarts

end Crypto.RISCV64.SailPort
