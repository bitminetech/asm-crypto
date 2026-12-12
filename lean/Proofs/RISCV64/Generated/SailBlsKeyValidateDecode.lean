import Proofs.RISCV64.Generated.SailBlsKeyValidateDecode.Part0
import Proofs.RISCV64.Generated.SailBlsKeyValidateDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsKeyValidateStarts : List Nat := blskeyvalidateDecodeStarts0 ++ (blskeyvalidateDecodeStarts1)

theorem blskeyvalidateDecodeStartsComplete : some (List.range Crypto.BlsKeyValidate.Image.riscvInstructions.length) = some checkedBlsKeyValidateStarts := by
  decide +kernel

theorem blskeyvalidateDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsKeyValidateStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsKeyValidate.Image.riscvInstructions) s off := by
  simp only [checkedBlsKeyValidateStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact blskeyvalidateDecodePart0 s profile off h0
  · exact blskeyvalidateDecodePart1 s profile off h1

#print axioms blskeyvalidateDecodeStartsComplete
#print axioms blskeyvalidateDecodeAtStarts

end Crypto.RISCV64.SailPort
