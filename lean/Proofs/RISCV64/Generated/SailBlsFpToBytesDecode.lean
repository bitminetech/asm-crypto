import Proofs.RISCV64.Generated.SailBlsFpToBytesDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFpToBytesDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFpToBytesDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFpToBytesDecode.Part3
import Proofs.RISCV64.Generated.SailBlsFpToBytesDecode.Part4
import Proofs.RISCV64.Generated.SailBlsFpToBytesDecode.Part5
import Proofs.RISCV64.Generated.SailBlsFpToBytesDecode.Part6

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFpToBytesStarts : List Nat := blsfptobytesDecodeStarts0 ++ (blsfptobytesDecodeStarts1 ++ (blsfptobytesDecodeStarts2 ++ (blsfptobytesDecodeStarts3 ++ (blsfptobytesDecodeStarts4 ++ (blsfptobytesDecodeStarts5 ++ (blsfptobytesDecodeStarts6))))))

theorem blsfptobytesDecodeStartsComplete : some (List.range Crypto.BlsFpToBytes.riscvInstructions.length) = some checkedBlsFpToBytesStarts := by
  decide +kernel

theorem blsfptobytesDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFpToBytesStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpToBytes.riscvInstructions) s off := by
  simp only [checkedBlsFpToBytesStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · exact blsfptobytesDecodePart0 s profile off h0
  · exact blsfptobytesDecodePart1 s profile off h1
  · exact blsfptobytesDecodePart2 s profile off h2
  · exact blsfptobytesDecodePart3 s profile off h3
  · exact blsfptobytesDecodePart4 s profile off h4
  · exact blsfptobytesDecodePart5 s profile off h5
  · exact blsfptobytesDecodePart6 s profile off h6

#print axioms blsfptobytesDecodeStartsComplete
#print axioms blsfptobytesDecodeAtStarts

end Crypto.RISCV64.SailPort
