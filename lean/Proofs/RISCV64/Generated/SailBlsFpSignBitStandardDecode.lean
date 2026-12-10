import Proofs.RISCV64.Generated.SailBlsFpSignBitStandardDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFpSignBitStandardDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFpSignBitStandardDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFpSignBitStandardDecode.Part3
import Proofs.RISCV64.Generated.SailBlsFpSignBitStandardDecode.Part4
import Proofs.RISCV64.Generated.SailBlsFpSignBitStandardDecode.Part5

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFpSignBitStandardStarts : List Nat := blsfpsignbitstandardDecodeStarts0 ++ (blsfpsignbitstandardDecodeStarts1 ++ (blsfpsignbitstandardDecodeStarts2 ++ (blsfpsignbitstandardDecodeStarts3 ++ (blsfpsignbitstandardDecodeStarts4 ++ (blsfpsignbitstandardDecodeStarts5)))))

theorem blsfpsignbitstandardDecodeStartsComplete : some (List.range Crypto.BlsFpSignBit.Standard.riscvInstructions.length) = some checkedBlsFpSignBitStandardStarts := by
  decide +kernel

theorem blsfpsignbitstandardDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFpSignBitStandardStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpSignBit.Standard.riscvInstructions) s off := by
  simp only [checkedBlsFpSignBitStandardStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5
  · exact blsfpsignbitstandardDecodePart0 s profile off h0
  · exact blsfpsignbitstandardDecodePart1 s profile off h1
  · exact blsfpsignbitstandardDecodePart2 s profile off h2
  · exact blsfpsignbitstandardDecodePart3 s profile off h3
  · exact blsfpsignbitstandardDecodePart4 s profile off h4
  · exact blsfpsignbitstandardDecodePart5 s profile off h5

#print axioms blsfpsignbitstandardDecodeStartsComplete
#print axioms blsfpsignbitstandardDecodeAtStarts

end Crypto.RISCV64.SailPort
