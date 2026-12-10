import Proofs.RISCV64.Generated.SailBlsFpToBytesStandardDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFpToBytesStandardDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFpToBytesStandardDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFpToBytesStandardDecode.Part3
import Proofs.RISCV64.Generated.SailBlsFpToBytesStandardDecode.Part4
import Proofs.RISCV64.Generated.SailBlsFpToBytesStandardDecode.Part5
import Proofs.RISCV64.Generated.SailBlsFpToBytesStandardDecode.Part6

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFpToBytesStandardStarts : List Nat := blsfptobytesstandardDecodeStarts0 ++ (blsfptobytesstandardDecodeStarts1 ++ (blsfptobytesstandardDecodeStarts2 ++ (blsfptobytesstandardDecodeStarts3 ++ (blsfptobytesstandardDecodeStarts4 ++ (blsfptobytesstandardDecodeStarts5 ++ (blsfptobytesstandardDecodeStarts6))))))

theorem blsfptobytesstandardDecodeStartsComplete : some (List.range Crypto.BlsFpToBytes.Standard.riscvInstructions.length) = some checkedBlsFpToBytesStandardStarts := by
  decide +kernel

theorem blsfptobytesstandardDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFpToBytesStandardStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpToBytes.Standard.riscvInstructions) s off := by
  simp only [checkedBlsFpToBytesStandardStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · exact blsfptobytesstandardDecodePart0 s profile off h0
  · exact blsfptobytesstandardDecodePart1 s profile off h1
  · exact blsfptobytesstandardDecodePart2 s profile off h2
  · exact blsfptobytesstandardDecodePart3 s profile off h3
  · exact blsfptobytesstandardDecodePart4 s profile off h4
  · exact blsfptobytesstandardDecodePart5 s profile off h5
  · exact blsfptobytesstandardDecodePart6 s profile off h6

#print axioms blsfptobytesstandardDecodeStartsComplete
#print axioms blsfptobytesstandardDecodeAtStarts

end Crypto.RISCV64.SailPort
