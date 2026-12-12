import Proofs.RISCV64.Generated.SailBlsFp2AddStandardDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp2AddStandardStarts : List Nat := blsfp2addstandardDecodeStarts0

theorem blsfp2addstandardDecodeStartsComplete : some (List.range Crypto.BlsFp2AddStandard.Image.riscvInstructions.length) = some checkedBlsFp2AddStandardStarts := by
  decide +kernel

theorem blsfp2addstandardDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp2AddStandardStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp2AddStandard.Image.riscvInstructions) s off := by
  exact blsfp2addstandardDecodePart0 s profile off h

#print axioms blsfp2addstandardDecodeStartsComplete
#print axioms blsfp2addstandardDecodeAtStarts

end Crypto.RISCV64.SailPort
