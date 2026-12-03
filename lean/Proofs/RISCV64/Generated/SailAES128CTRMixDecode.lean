import Proofs.RISCV64.Generated.SailAES128CTRMixDecode.Part0
import Proofs.RISCV64.Generated.SailAES128CTRMixDecode.Part1
import Proofs.RISCV64.Generated.SailAES128CTRMixDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedAES128CTRMixStarts : List Nat := aes128ctrmixDecodeStarts0 ++ (aes128ctrmixDecodeStarts1 ++ (aes128ctrmixDecodeStarts2))

theorem aes128ctrmixDecodeStartsComplete : some (List.range Crypto.AES128CTR.RISCV64.mixInstructions.length) = some checkedAES128CTRMixStarts := by
  decide +kernel

theorem aes128ctrmixDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedAES128CTRMixStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.mixInstructions) s off := by
  simp only [checkedAES128CTRMixStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact aes128ctrmixDecodePart0 s profile off h0
  · exact aes128ctrmixDecodePart1 s profile off h1
  · exact aes128ctrmixDecodePart2 s profile off h2

#print axioms aes128ctrmixDecodeStartsComplete
#print axioms aes128ctrmixDecodeAtStarts

end Crypto.RISCV64.SailPort
