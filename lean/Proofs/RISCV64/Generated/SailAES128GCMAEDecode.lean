import Proofs.RISCV64.Generated.SailAES128GCMAEDecode.Part0
import Proofs.RISCV64.Generated.SailAES128GCMAEDecode.Part1
import Proofs.RISCV64.Generated.SailAES128GCMAEDecode.Part2
import Proofs.RISCV64.Generated.SailAES128GCMAEDecode.Part3
import Proofs.RISCV64.Generated.SailAES128GCMAEDecode.Part4
import Proofs.RISCV64.Generated.SailAES128GCMAEDecode.Part5
import Proofs.RISCV64.Generated.SailAES128GCMAEDecode.Part6
import Proofs.RISCV64.Generated.SailAES128GCMAEDecode.Part7

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedAES128GCMAEStarts : List Nat := aes128gcmaeDecodeStarts0 ++ (aes128gcmaeDecodeStarts1 ++ (aes128gcmaeDecodeStarts2 ++ (aes128gcmaeDecodeStarts3 ++ (aes128gcmaeDecodeStarts4 ++ (aes128gcmaeDecodeStarts5 ++ (aes128gcmaeDecodeStarts6 ++ (aes128gcmaeDecodeStarts7)))))))

theorem aes128gcmaeDecodeStartsComplete : some (List.range Crypto.AES128GCMAE.RISCV64.instructions.length) = some checkedAES128GCMAEStarts := by
  decide +kernel

theorem aes128gcmaeDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedAES128GCMAEStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAE.RISCV64.instructions) s off := by
  simp only [checkedAES128GCMAEStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact aes128gcmaeDecodePart0 s profile off h0
  · exact aes128gcmaeDecodePart1 s profile off h1
  · exact aes128gcmaeDecodePart2 s profile off h2
  · exact aes128gcmaeDecodePart3 s profile off h3
  · exact aes128gcmaeDecodePart4 s profile off h4
  · exact aes128gcmaeDecodePart5 s profile off h5
  · exact aes128gcmaeDecodePart6 s profile off h6
  · exact aes128gcmaeDecodePart7 s profile off h7

#print axioms aes128gcmaeDecodeStartsComplete
#print axioms aes128gcmaeDecodeAtStarts

end Crypto.RISCV64.SailPort
