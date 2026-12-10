import Proofs.RISCV64.Generated.SailBlsG1DoubleStandardDecode.Part0
import Proofs.RISCV64.Generated.SailBlsG1DoubleStandardDecode.Part1
import Proofs.RISCV64.Generated.SailBlsG1DoubleStandardDecode.Part2
import Proofs.RISCV64.Generated.SailBlsG1DoubleStandardDecode.Part3
import Proofs.RISCV64.Generated.SailBlsG1DoubleStandardDecode.Part4
import Proofs.RISCV64.Generated.SailBlsG1DoubleStandardDecode.Part5
import Proofs.RISCV64.Generated.SailBlsG1DoubleStandardDecode.Part6
import Proofs.RISCV64.Generated.SailBlsG1DoubleStandardDecode.Part7

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsG1DoubleStandardStarts : List Nat := blsg1doublestandardDecodeStarts0 ++ (blsg1doublestandardDecodeStarts1 ++ (blsg1doublestandardDecodeStarts2 ++ (blsg1doublestandardDecodeStarts3 ++ (blsg1doublestandardDecodeStarts4 ++ (blsg1doublestandardDecodeStarts5 ++ (blsg1doublestandardDecodeStarts6 ++ (blsg1doublestandardDecodeStarts7)))))))

theorem blsg1doublestandardDecodeStartsComplete : some (List.range Crypto.BlsG1Double.StandardImage.riscvInstructions.length) = some checkedBlsG1DoubleStandardStarts := by
  decide +kernel

theorem blsg1doublestandardDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsG1DoubleStandardStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsG1Double.StandardImage.riscvInstructions) s off := by
  simp only [checkedBlsG1DoubleStandardStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact blsg1doublestandardDecodePart0 s profile off h0
  · exact blsg1doublestandardDecodePart1 s profile off h1
  · exact blsg1doublestandardDecodePart2 s profile off h2
  · exact blsg1doublestandardDecodePart3 s profile off h3
  · exact blsg1doublestandardDecodePart4 s profile off h4
  · exact blsg1doublestandardDecodePart5 s profile off h5
  · exact blsg1doublestandardDecodePart6 s profile off h6
  · exact blsg1doublestandardDecodePart7 s profile off h7

#print axioms blsg1doublestandardDecodeStartsComplete
#print axioms blsg1doublestandardDecodeAtStarts

end Crypto.RISCV64.SailPort
