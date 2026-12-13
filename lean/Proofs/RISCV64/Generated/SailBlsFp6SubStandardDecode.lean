import Proofs.RISCV64.Generated.SailBlsFp6SubStandardDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp6SubStandardStarts : List Nat := blsfp6substandardDecodeStarts0

theorem blsfp6substandardDecodeStartsComplete : some (List.range Crypto.BlsFp6SubStandard.Image.riscvInstructions.length) = some checkedBlsFp6SubStandardStarts := by
  decide +kernel

theorem blsfp6substandardDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp6SubStandardStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6SubStandard.Image.riscvInstructions) s off := by
  exact blsfp6substandardDecodePart0 s profile off h

#print axioms blsfp6substandardDecodeStartsComplete
#print axioms blsfp6substandardDecodeAtStarts

end Crypto.RISCV64.SailPort
