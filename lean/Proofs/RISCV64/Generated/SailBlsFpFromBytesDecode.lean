import Proofs.RISCV64.Generated.SailBlsFpFromBytesDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFpFromBytesDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFpFromBytesDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFpFromBytesDecode.Part3
import Proofs.RISCV64.Generated.SailBlsFpFromBytesDecode.Part4
import Proofs.RISCV64.Generated.SailBlsFpFromBytesDecode.Part5
import Proofs.RISCV64.Generated.SailBlsFpFromBytesDecode.Part6
import Proofs.RISCV64.Generated.SailBlsFpFromBytesDecode.Part7
import Proofs.RISCV64.Generated.SailBlsFpFromBytesDecode.Part8
import Proofs.RISCV64.Generated.SailBlsFpFromBytesDecode.Part9
import Proofs.RISCV64.Generated.SailBlsFpFromBytesDecode.Part10
import Proofs.RISCV64.Generated.SailBlsFpFromBytesDecode.Part11

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFpFromBytesStarts : List Nat := blsfpfrombytesDecodeStarts0 ++ (blsfpfrombytesDecodeStarts1 ++ (blsfpfrombytesDecodeStarts2 ++ (blsfpfrombytesDecodeStarts3 ++ (blsfpfrombytesDecodeStarts4 ++ (blsfpfrombytesDecodeStarts5 ++ (blsfpfrombytesDecodeStarts6 ++ (blsfpfrombytesDecodeStarts7 ++ (blsfpfrombytesDecodeStarts8 ++ (blsfpfrombytesDecodeStarts9 ++ (blsfpfrombytesDecodeStarts10 ++ (blsfpfrombytesDecodeStarts11)))))))))))

theorem blsfpfrombytesDecodeStartsComplete : some (List.range Crypto.BlsFpFromBytes.riscvInstructions.length) = some checkedBlsFpFromBytesStarts := by
  decide +kernel

theorem blsfpfrombytesDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFpFromBytesStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpFromBytes.riscvInstructions) s off := by
  simp only [checkedBlsFpFromBytesStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  · exact blsfpfrombytesDecodePart0 s profile off h0
  · exact blsfpfrombytesDecodePart1 s profile off h1
  · exact blsfpfrombytesDecodePart2 s profile off h2
  · exact blsfpfrombytesDecodePart3 s profile off h3
  · exact blsfpfrombytesDecodePart4 s profile off h4
  · exact blsfpfrombytesDecodePart5 s profile off h5
  · exact blsfpfrombytesDecodePart6 s profile off h6
  · exact blsfpfrombytesDecodePart7 s profile off h7
  · exact blsfpfrombytesDecodePart8 s profile off h8
  · exact blsfpfrombytesDecodePart9 s profile off h9
  · exact blsfpfrombytesDecodePart10 s profile off h10
  · exact blsfpfrombytesDecodePart11 s profile off h11

#print axioms blsfpfrombytesDecodeStartsComplete
#print axioms blsfpfrombytesDecodeAtStarts

end Crypto.RISCV64.SailPort
