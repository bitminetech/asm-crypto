import Proofs.RISCV64.Generated.SailAES128CTRExpandDecode.Part0
import Proofs.RISCV64.Generated.SailAES128CTRExpandDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedAES128CTRExpandStarts : List Nat := aes128ctrexpandDecodeStarts0 ++ (aes128ctrexpandDecodeStarts1)

theorem aes128ctrexpandDecodeStartsComplete : some (List.range Crypto.AES128CTR.RISCV64.expandInstructions.length) = some checkedAES128CTRExpandStarts := by
  decide +kernel

theorem aes128ctrexpandDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedAES128CTRExpandStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.expandInstructions) s off := by
  simp only [checkedAES128CTRExpandStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact aes128ctrexpandDecodePart0 s profile off h0
  · exact aes128ctrexpandDecodePart1 s profile off h1

#print axioms aes128ctrexpandDecodeStartsComplete
#print axioms aes128ctrexpandDecodeAtStarts

end Crypto.RISCV64.SailPort
