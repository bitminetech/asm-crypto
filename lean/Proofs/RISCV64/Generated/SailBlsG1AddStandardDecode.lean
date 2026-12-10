import Proofs.RISCV64.Generated.SailBlsG1AddStandardDecode.Part0
import Proofs.RISCV64.Generated.SailBlsG1AddStandardDecode.Part1
import Proofs.RISCV64.Generated.SailBlsG1AddStandardDecode.Part2
import Proofs.RISCV64.Generated.SailBlsG1AddStandardDecode.Part3
import Proofs.RISCV64.Generated.SailBlsG1AddStandardDecode.Part4
import Proofs.RISCV64.Generated.SailBlsG1AddStandardDecode.Part5
import Proofs.RISCV64.Generated.SailBlsG1AddStandardDecode.Part6
import Proofs.RISCV64.Generated.SailBlsG1AddStandardDecode.Part7
import Proofs.RISCV64.Generated.SailBlsG1AddStandardDecode.Part8

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsG1AddStandardStarts : List Nat := blsg1addstandardDecodeStarts0 ++ (blsg1addstandardDecodeStarts1 ++ (blsg1addstandardDecodeStarts2 ++ (blsg1addstandardDecodeStarts3 ++ (blsg1addstandardDecodeStarts4 ++ (blsg1addstandardDecodeStarts5 ++ (blsg1addstandardDecodeStarts6 ++ (blsg1addstandardDecodeStarts7 ++ (blsg1addstandardDecodeStarts8))))))))

theorem blsg1addstandardDecodeStartsComplete : some (List.range Crypto.BlsG1Add.StandardImage.riscvInstructions.length) = some checkedBlsG1AddStandardStarts := by
  decide +kernel

theorem blsg1addstandardDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsG1AddStandardStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsG1Add.StandardImage.riscvInstructions) s off := by
  simp only [checkedBlsG1AddStandardStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact blsg1addstandardDecodePart0 s profile off h0
  · exact blsg1addstandardDecodePart1 s profile off h1
  · exact blsg1addstandardDecodePart2 s profile off h2
  · exact blsg1addstandardDecodePart3 s profile off h3
  · exact blsg1addstandardDecodePart4 s profile off h4
  · exact blsg1addstandardDecodePart5 s profile off h5
  · exact blsg1addstandardDecodePart6 s profile off h6
  · exact blsg1addstandardDecodePart7 s profile off h7
  · exact blsg1addstandardDecodePart8 s profile off h8

#print axioms blsg1addstandardDecodeStartsComplete
#print axioms blsg1addstandardDecodeAtStarts

end Crypto.RISCV64.SailPort
