import Proofs.RISCV64.Generated.SailAES128CTRCtrxorDecode.Part0
import Proofs.RISCV64.Generated.SailAES128CTRCtrxorDecode.Part1
import Proofs.RISCV64.Generated.SailAES128CTRCtrxorDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedAES128CTRCtrxorStarts : List Nat := aes128ctrctrxorDecodeStarts0 ++ (aes128ctrctrxorDecodeStarts1 ++ (aes128ctrctrxorDecodeStarts2))

theorem aes128ctrctrxorDecodeStartsComplete : some (List.range Crypto.AES128CTR.RISCV64.ctrXorInstructions.length) = some checkedAES128CTRCtrxorStarts := by
  decide +kernel

theorem aes128ctrctrxorDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedAES128CTRCtrxorStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.ctrXorInstructions) s off := by
  simp only [checkedAES128CTRCtrxorStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact aes128ctrctrxorDecodePart0 s profile off h0
  · exact aes128ctrctrxorDecodePart1 s profile off h1
  · exact aes128ctrctrxorDecodePart2 s profile off h2

#print axioms aes128ctrctrxorDecodeStartsComplete
#print axioms aes128ctrctrxorDecodeAtStarts

end Crypto.RISCV64.SailPort
