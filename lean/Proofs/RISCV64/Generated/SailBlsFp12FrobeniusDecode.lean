import Proofs.RISCV64.Generated.SailBlsFp12FrobeniusDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp12FrobeniusDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFp12FrobeniusDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFp12FrobeniusDecode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp12FrobeniusStarts : List Nat := blsfp12frobeniusDecodeStarts0 ++ (blsfp12frobeniusDecodeStarts1 ++ (blsfp12frobeniusDecodeStarts2 ++ (blsfp12frobeniusDecodeStarts3)))

theorem blsfp12frobeniusDecodeStartsComplete : some (List.range Crypto.BlsFp12Frobenius.riscvInstructions.length) = some checkedBlsFp12FrobeniusStarts := by
  decide +kernel

theorem blsfp12frobeniusDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp12FrobeniusStarts) : (ChunkImageDecodeAt frobeniusInstruction Crypto.BlsFp12Frobenius.RISCV64.decodeChunk Crypto.BlsFp12Frobenius.riscvInstructions) s off := by
  simp only [checkedBlsFp12FrobeniusStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact blsfp12frobeniusDecodePart0 s profile off h0
  · exact blsfp12frobeniusDecodePart1 s profile off h1
  · exact blsfp12frobeniusDecodePart2 s profile off h2
  · exact blsfp12frobeniusDecodePart3 s profile off h3

#print axioms blsfp12frobeniusDecodeStartsComplete
#print axioms blsfp12frobeniusDecodeAtStarts

end Crypto.RISCV64.SailPort
