import Proofs.RISCV64.Generated.SailBlsFp12CyclotomicPowDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp12CyclotomicPowDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFp12CyclotomicPowDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFp12CyclotomicPowDecode.Part3
import Proofs.RISCV64.Generated.SailBlsFp12CyclotomicPowDecode.Part4
import Proofs.RISCV64.Generated.SailBlsFp12CyclotomicPowDecode.Part5

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp12CyclotomicPowStarts : List Nat := blsfp12cyclotomicpowDecodeStarts0 ++ (blsfp12cyclotomicpowDecodeStarts1 ++ (blsfp12cyclotomicpowDecodeStarts2 ++ (blsfp12cyclotomicpowDecodeStarts3 ++ (blsfp12cyclotomicpowDecodeStarts4 ++ (blsfp12cyclotomicpowDecodeStarts5)))))

theorem blsfp12cyclotomicpowDecodeStartsComplete : some (List.range Crypto.BlsFp12CyclotomicPow.riscvInstructions.length) = some checkedBlsFp12CyclotomicPowStarts := by
  decide +kernel

theorem blsfp12cyclotomicpowDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp12CyclotomicPowStarts) : (ChunkImageDecodeAt Crypto.BlsFp12CyclotomicPow.RISCV64.sailInstruction Crypto.BlsFp12CyclotomicPow.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicPow.riscvInstructions) s off := by
  simp only [checkedBlsFp12CyclotomicPowStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5
  · exact blsfp12cyclotomicpowDecodePart0 s profile off h0
  · exact blsfp12cyclotomicpowDecodePart1 s profile off h1
  · exact blsfp12cyclotomicpowDecodePart2 s profile off h2
  · exact blsfp12cyclotomicpowDecodePart3 s profile off h3
  · exact blsfp12cyclotomicpowDecodePart4 s profile off h4
  · exact blsfp12cyclotomicpowDecodePart5 s profile off h5

#print axioms blsfp12cyclotomicpowDecodeStartsComplete
#print axioms blsfp12cyclotomicpowDecodeAtStarts

end Crypto.RISCV64.SailPort
