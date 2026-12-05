import Proofs.RISCV64.Generated.SailBlsFpSignBitDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFpSignBitDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFpSignBitDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFpSignBitDecode.Part3
import Proofs.RISCV64.Generated.SailBlsFpSignBitDecode.Part4
import Proofs.RISCV64.Generated.SailBlsFpSignBitDecode.Part5

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFpSignBitStarts : List Nat := blsfpsignbitDecodeStarts0 ++ (blsfpsignbitDecodeStarts1 ++ (blsfpsignbitDecodeStarts2 ++ (blsfpsignbitDecodeStarts3 ++ (blsfpsignbitDecodeStarts4 ++ (blsfpsignbitDecodeStarts5)))))

theorem blsfpsignbitDecodeStartsComplete : some (List.range Crypto.BlsFpSignBit.riscvInstructions.length) = some checkedBlsFpSignBitStarts := by
  decide +kernel

theorem blsfpsignbitDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFpSignBitStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpSignBit.riscvInstructions) s off := by
  simp only [checkedBlsFpSignBitStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5
  · exact blsfpsignbitDecodePart0 s profile off h0
  · exact blsfpsignbitDecodePart1 s profile off h1
  · exact blsfpsignbitDecodePart2 s profile off h2
  · exact blsfpsignbitDecodePart3 s profile off h3
  · exact blsfpsignbitDecodePart4 s profile off h4
  · exact blsfpsignbitDecodePart5 s profile off h5

#print axioms blsfpsignbitDecodeStartsComplete
#print axioms blsfpsignbitDecodeAtStarts

end Crypto.RISCV64.SailPort
