import Proofs.RISCV64.Generated.SailBlsFp2SignBitDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp2SignBitDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFp2SignBitDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFp2SignBitDecode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp2SignBitStarts : List Nat := blsfp2signbitDecodeStarts0 ++ (blsfp2signbitDecodeStarts1 ++ (blsfp2signbitDecodeStarts2 ++ (blsfp2signbitDecodeStarts3)))

theorem blsfp2signbitDecodeStartsComplete : some (List.range (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4)).length) = some checkedBlsFp2SignBitStarts := by
  decide +kernel

theorem blsfp2signbitDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp2SignBitStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.BlsFp2SignBit.riscvInstructions.take (Crypto.BlsFp2SignBit.riscvInstructions.length - 4))) s off := by
  simp only [checkedBlsFp2SignBitStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact blsfp2signbitDecodePart0 s profile off h0
  · exact blsfp2signbitDecodePart1 s profile off h1
  · exact blsfp2signbitDecodePart2 s profile off h2
  · exact blsfp2signbitDecodePart3 s profile off h3

#print axioms blsfp2signbitDecodeStartsComplete
#print axioms blsfp2signbitDecodeAtStarts

end Crypto.RISCV64.SailPort
