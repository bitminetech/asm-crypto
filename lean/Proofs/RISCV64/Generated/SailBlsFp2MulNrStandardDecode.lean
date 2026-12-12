import Proofs.RISCV64.Generated.SailBlsFp2MulNrStandardDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp2MulNrStandardStarts : List Nat := blsfp2mulnrstandardDecodeStarts0

theorem blsfp2mulnrstandardDecodeStartsComplete : some (List.range Crypto.BlsFp2MulNrStandard.Image.riscvInstructions.length) = some checkedBlsFp2MulNrStandardStarts := by
  decide +kernel

theorem blsfp2mulnrstandardDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp2MulNrStandardStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp2MulNrStandard.Image.riscvInstructions) s off := by
  exact blsfp2mulnrstandardDecodePart0 s profile off h

#print axioms blsfp2mulnrstandardDecodeStartsComplete
#print axioms blsfp2mulnrstandardDecodeAtStarts

end Crypto.RISCV64.SailPort
