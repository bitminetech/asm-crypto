import Proofs.RISCV64.Generated.SailBlsFp2SignBitStandardDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp2SignBitStandardDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFp2SignBitStandardDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp2SignBitStandardStarts : List Nat := blsfp2signbitstandardDecodeStarts0 ++ (blsfp2signbitstandardDecodeStarts1 ++ (blsfp2signbitstandardDecodeStarts2))

theorem blsfp2signbitstandardDecodeStartsComplete : some (List.range (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3)).length) = some checkedBlsFp2SignBitStandardStarts := by
  decide +kernel

theorem blsfp2signbitstandardDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp2SignBitStandardStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 3))) s off := by
  simp only [checkedBlsFp2SignBitStandardStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact blsfp2signbitstandardDecodePart0 s profile off h0
  · exact blsfp2signbitstandardDecodePart1 s profile off h1
  · exact blsfp2signbitstandardDecodePart2 s profile off h2

#print axioms blsfp2signbitstandardDecodeStartsComplete
#print axioms blsfp2signbitstandardDecodeAtStarts

end Crypto.RISCV64.SailPort
