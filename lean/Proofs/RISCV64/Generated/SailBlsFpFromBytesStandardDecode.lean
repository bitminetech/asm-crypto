import Proofs.RISCV64.Generated.SailBlsFpFromBytesStandardDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFpFromBytesStandardDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFpFromBytesStandardDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFpFromBytesStandardDecode.Part3
import Proofs.RISCV64.Generated.SailBlsFpFromBytesStandardDecode.Part4
import Proofs.RISCV64.Generated.SailBlsFpFromBytesStandardDecode.Part5
import Proofs.RISCV64.Generated.SailBlsFpFromBytesStandardDecode.Part6
import Proofs.RISCV64.Generated.SailBlsFpFromBytesStandardDecode.Part7
import Proofs.RISCV64.Generated.SailBlsFpFromBytesStandardDecode.Part8
import Proofs.RISCV64.Generated.SailBlsFpFromBytesStandardDecode.Part9
import Proofs.RISCV64.Generated.SailBlsFpFromBytesStandardDecode.Part10
import Proofs.RISCV64.Generated.SailBlsFpFromBytesStandardDecode.Part11

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFpFromBytesStandardStarts : List Nat := blsfpfrombytesstandardDecodeStarts0 ++ (blsfpfrombytesstandardDecodeStarts1 ++ (blsfpfrombytesstandardDecodeStarts2 ++ (blsfpfrombytesstandardDecodeStarts3 ++ (blsfpfrombytesstandardDecodeStarts4 ++ (blsfpfrombytesstandardDecodeStarts5 ++ (blsfpfrombytesstandardDecodeStarts6 ++ (blsfpfrombytesstandardDecodeStarts7 ++ (blsfpfrombytesstandardDecodeStarts8 ++ (blsfpfrombytesstandardDecodeStarts9 ++ (blsfpfrombytesstandardDecodeStarts10 ++ (blsfpfrombytesstandardDecodeStarts11)))))))))))

theorem blsfpfrombytesstandardDecodeStartsComplete : some (List.range Crypto.BlsFpFromBytes.Standard.riscvInstructions.length) = some checkedBlsFpFromBytesStandardStarts := by
  decide +kernel

theorem blsfpfrombytesstandardDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFpFromBytesStandardStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.Standard.riscvInstructions) s off := by
  simp only [checkedBlsFpFromBytesStandardStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  · exact blsfpfrombytesstandardDecodePart0 s profile off h0
  · exact blsfpfrombytesstandardDecodePart1 s profile off h1
  · exact blsfpfrombytesstandardDecodePart2 s profile off h2
  · exact blsfpfrombytesstandardDecodePart3 s profile off h3
  · exact blsfpfrombytesstandardDecodePart4 s profile off h4
  · exact blsfpfrombytesstandardDecodePart5 s profile off h5
  · exact blsfpfrombytesstandardDecodePart6 s profile off h6
  · exact blsfpfrombytesstandardDecodePart7 s profile off h7
  · exact blsfpfrombytesstandardDecodePart8 s profile off h8
  · exact blsfpfrombytesstandardDecodePart9 s profile off h9
  · exact blsfpfrombytesstandardDecodePart10 s profile off h10
  · exact blsfpfrombytesstandardDecodePart11 s profile off h11

#print axioms blsfpfrombytesstandardDecodeStartsComplete
#print axioms blsfpfrombytesstandardDecodeAtStarts

end Crypto.RISCV64.SailPort
