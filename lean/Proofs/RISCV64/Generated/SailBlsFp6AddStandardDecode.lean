import Proofs.RISCV64.Generated.SailBlsFp6AddStandardDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp6AddStandardStarts : List Nat := blsfp6addstandardDecodeStarts0

theorem blsfp6addstandardDecodeStartsComplete : some (List.range Crypto.BlsFp6AddStandard.Image.riscvInstructions.length) = some checkedBlsFp6AddStandardStarts := by
  decide +kernel

theorem blsfp6addstandardDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp6AddStandardStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp6AddStandard.Image.riscvInstructions) s off := by
  exact blsfp6addstandardDecodePart0 s profile off h

#print axioms blsfp6addstandardDecodeStartsComplete
#print axioms blsfp6addstandardDecodeAtStarts

end Crypto.RISCV64.SailPort
