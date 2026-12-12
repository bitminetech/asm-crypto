import Proofs.RISCV64.Generated.SailBlsFp2SubStandardDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp2SubStandardStarts : List Nat := blsfp2substandardDecodeStarts0

theorem blsfp2substandardDecodeStartsComplete : some (List.range Crypto.BlsFp2SubStandard.Image.riscvInstructions.length) = some checkedBlsFp2SubStandardStarts := by
  decide +kernel

theorem blsfp2substandardDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp2SubStandardStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp2SubStandard.Image.riscvInstructions) s off := by
  exact blsfp2substandardDecodePart0 s profile off h

#print axioms blsfp2substandardDecodeStartsComplete
#print axioms blsfp2substandardDecodeAtStarts

end Crypto.RISCV64.SailPort
