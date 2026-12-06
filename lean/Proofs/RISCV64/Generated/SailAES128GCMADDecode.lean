import Proofs.RISCV64.Generated.SailAES128GCMADDecode.Part0
import Proofs.RISCV64.Generated.SailAES128GCMADDecode.Part1
import Proofs.RISCV64.Generated.SailAES128GCMADDecode.Part2
import Proofs.RISCV64.Generated.SailAES128GCMADDecode.Part3
import Proofs.RISCV64.Generated.SailAES128GCMADDecode.Part4
import Proofs.RISCV64.Generated.SailAES128GCMADDecode.Part5
import Proofs.RISCV64.Generated.SailAES128GCMADDecode.Part6
import Proofs.RISCV64.Generated.SailAES128GCMADDecode.Part7
import Proofs.RISCV64.Generated.SailAES128GCMADDecode.Part8

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedAES128GCMADStarts : List Nat := aes128gcmadDecodeStarts0 ++ (aes128gcmadDecodeStarts1 ++ (aes128gcmadDecodeStarts2 ++ (aes128gcmadDecodeStarts3 ++ (aes128gcmadDecodeStarts4 ++ (aes128gcmadDecodeStarts5 ++ (aes128gcmadDecodeStarts6 ++ (aes128gcmadDecodeStarts7 ++ (aes128gcmadDecodeStarts8))))))))

theorem aes128gcmadDecodeStartsComplete : some (List.range Crypto.AES128GCMAD.RISCV64.instructions.length) = some checkedAES128GCMADStarts := by
  decide +kernel

theorem aes128gcmadDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedAES128GCMADStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAD.RISCV64.instructions) s off := by
  simp only [checkedAES128GCMADStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact aes128gcmadDecodePart0 s profile off h0
  · exact aes128gcmadDecodePart1 s profile off h1
  · exact aes128gcmadDecodePart2 s profile off h2
  · exact aes128gcmadDecodePart3 s profile off h3
  · exact aes128gcmadDecodePart4 s profile off h4
  · exact aes128gcmadDecodePart5 s profile off h5
  · exact aes128gcmadDecodePart6 s profile off h6
  · exact aes128gcmadDecodePart7 s profile off h7
  · exact aes128gcmadDecodePart8 s profile off h8

#print axioms aes128gcmadDecodeStartsComplete
#print axioms aes128gcmadDecodeAtStarts

end Crypto.RISCV64.SailPort
