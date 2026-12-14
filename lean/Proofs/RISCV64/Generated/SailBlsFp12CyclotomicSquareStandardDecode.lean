import Proofs.RISCV64.Generated.SailBlsFp12CyclotomicSquareStandardDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp12CyclotomicSquareStandardDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFp12CyclotomicSquareStandardDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFp12CyclotomicSquareStandardDecode.Part3
import Proofs.RISCV64.Generated.SailBlsFp12CyclotomicSquareStandardDecode.Part4
import Proofs.RISCV64.Generated.SailBlsFp12CyclotomicSquareStandardDecode.Part5
import Proofs.RISCV64.Generated.SailBlsFp12CyclotomicSquareStandardDecode.Part6
import Proofs.RISCV64.Generated.SailBlsFp12CyclotomicSquareStandardDecode.Part7
import Proofs.RISCV64.Generated.SailBlsFp12CyclotomicSquareStandardDecode.Part8
import Proofs.RISCV64.Generated.SailBlsFp12CyclotomicSquareStandardDecode.Part9
import Proofs.RISCV64.Generated.SailBlsFp12CyclotomicSquareStandardDecode.Part10
import Proofs.RISCV64.Generated.SailBlsFp12CyclotomicSquareStandardDecode.Part11

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp12CyclotomicSquareStandardStarts : List Nat := blsfp12cyclotomicsquarestandardDecodeStarts0 ++ (blsfp12cyclotomicsquarestandardDecodeStarts1 ++ (blsfp12cyclotomicsquarestandardDecodeStarts2 ++ (blsfp12cyclotomicsquarestandardDecodeStarts3 ++ (blsfp12cyclotomicsquarestandardDecodeStarts4 ++ (blsfp12cyclotomicsquarestandardDecodeStarts5 ++ (blsfp12cyclotomicsquarestandardDecodeStarts6 ++ (blsfp12cyclotomicsquarestandardDecodeStarts7 ++ (blsfp12cyclotomicsquarestandardDecodeStarts8 ++ (blsfp12cyclotomicsquarestandardDecodeStarts9 ++ (blsfp12cyclotomicsquarestandardDecodeStarts10 ++ (blsfp12cyclotomicsquarestandardDecodeStarts11)))))))))))

theorem blsfp12cyclotomicsquarestandardDecodeStartsComplete : some (List.range Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions.length) = some checkedBlsFp12CyclotomicSquareStandardStarts := by
  decide +kernel

theorem blsfp12cyclotomicsquarestandardDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp12CyclotomicSquareStandardStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquareStandard.riscvInstructions) s off := by
  simp only [checkedBlsFp12CyclotomicSquareStandardStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  · exact blsfp12cyclotomicsquarestandardDecodePart0 s profile off h0
  · exact blsfp12cyclotomicsquarestandardDecodePart1 s profile off h1
  · exact blsfp12cyclotomicsquarestandardDecodePart2 s profile off h2
  · exact blsfp12cyclotomicsquarestandardDecodePart3 s profile off h3
  · exact blsfp12cyclotomicsquarestandardDecodePart4 s profile off h4
  · exact blsfp12cyclotomicsquarestandardDecodePart5 s profile off h5
  · exact blsfp12cyclotomicsquarestandardDecodePart6 s profile off h6
  · exact blsfp12cyclotomicsquarestandardDecodePart7 s profile off h7
  · exact blsfp12cyclotomicsquarestandardDecodePart8 s profile off h8
  · exact blsfp12cyclotomicsquarestandardDecodePart9 s profile off h9
  · exact blsfp12cyclotomicsquarestandardDecodePart10 s profile off h10
  · exact blsfp12cyclotomicsquarestandardDecodePart11 s profile off h11

#print axioms blsfp12cyclotomicsquarestandardDecodeStartsComplete
#print axioms blsfp12cyclotomicsquarestandardDecodeAtStarts

end Crypto.RISCV64.SailPort
