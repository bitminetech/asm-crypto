import Proofs.RISCV64.Generated.SailAES128CTREncrypt4Decode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedAES128CTREncrypt4Starts : List Nat := aes128ctrencrypt4DecodeStarts0

theorem aes128ctrencrypt4DecodeStartsComplete : some (List.range Crypto.AES128CTR.RISCV64.encrypt4Instructions.length) = some checkedAES128CTREncrypt4Starts := by
  decide +kernel

theorem aes128ctrencrypt4DecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedAES128CTREncrypt4Starts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s off := by
  exact aes128ctrencrypt4DecodePart0 s profile off h

#print axioms aes128ctrencrypt4DecodeStartsComplete
#print axioms aes128ctrencrypt4DecodeAtStarts

end Crypto.RISCV64.SailPort
