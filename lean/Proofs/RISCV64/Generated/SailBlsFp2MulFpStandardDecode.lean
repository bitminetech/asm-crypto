import Proofs.RISCV64.Generated.SailBlsFp2MulFpStandardDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp2MulFpStandardStarts : List Nat := blsfp2mulfpstandardDecodeStarts0

theorem blsfp2mulfpstandardDecodeStartsComplete : some (List.range Crypto.BlsFp2MulFpStandard.Image.riscvInstructions.length) = some checkedBlsFp2MulFpStandardStarts := by
  decide +kernel

theorem blsfp2mulfpstandardDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp2MulFpStandardStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp2MulFpStandard.Image.riscvInstructions) s off := by
  exact blsfp2mulfpstandardDecodePart0 s profile off h

#print axioms blsfp2mulfpstandardDecodeStartsComplete
#print axioms blsfp2mulfpstandardDecodeAtStarts

end Crypto.RISCV64.SailPort
