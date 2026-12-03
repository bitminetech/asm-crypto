import Proofs.RISCV64.Generated.SailAES128CTRCtrDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedAES128CTRCtrStarts : List Nat := aes128ctrctrDecodeStarts0

theorem aes128ctrctrDecodeStartsComplete : some (List.range Crypto.AES128CTR.RISCV64.ctrInstructions.length) = some checkedAES128CTRCtrStarts := by
  decide +kernel

theorem aes128ctrctrDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedAES128CTRCtrStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.ctrInstructions) s off := by
  exact aes128ctrctrDecodePart0 s profile off h

#print axioms aes128ctrctrDecodeStartsComplete
#print axioms aes128ctrctrDecodeAtStarts

end Crypto.RISCV64.SailPort
