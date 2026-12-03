import Proofs.RISCV64.Generated.SailAES128CTRBitsliceDecode.Part0
import Proofs.RISCV64.Generated.SailAES128CTRBitsliceDecode.Part1
import Proofs.RISCV64.Generated.SailAES128CTRBitsliceDecode.Part2
import Proofs.RISCV64.Generated.SailAES128CTRBitsliceDecode.Part3
import Proofs.RISCV64.Generated.SailAES128CTRBitsliceDecode.Part4

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedAES128CTRBitsliceStarts : List Nat := aes128ctrbitsliceDecodeStarts0 ++ (aes128ctrbitsliceDecodeStarts1 ++ (aes128ctrbitsliceDecodeStarts2 ++ (aes128ctrbitsliceDecodeStarts3 ++ (aes128ctrbitsliceDecodeStarts4))))

theorem aes128ctrbitsliceDecodeStartsComplete : some (List.range Crypto.AES128CTR.RISCV64.bitsliceInstructions.length) = some checkedAES128CTRBitsliceStarts := by
  decide +kernel

theorem aes128ctrbitsliceDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedAES128CTRBitsliceStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.bitsliceInstructions) s off := by
  simp only [checkedAES128CTRBitsliceStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4
  · exact aes128ctrbitsliceDecodePart0 s profile off h0
  · exact aes128ctrbitsliceDecodePart1 s profile off h1
  · exact aes128ctrbitsliceDecodePart2 s profile off h2
  · exact aes128ctrbitsliceDecodePart3 s profile off h3
  · exact aes128ctrbitsliceDecodePart4 s profile off h4

#print axioms aes128ctrbitsliceDecodeStartsComplete
#print axioms aes128ctrbitsliceDecodeAtStarts

end Crypto.RISCV64.SailPort
