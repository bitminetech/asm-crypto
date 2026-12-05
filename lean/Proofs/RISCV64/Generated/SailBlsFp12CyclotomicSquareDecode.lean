import Proofs.RISCV64.Generated.SailBlsFp12CyclotomicSquareDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp12CyclotomicSquareDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFp12CyclotomicSquareDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFp12CyclotomicSquareDecode.Part3
import Proofs.RISCV64.Generated.SailBlsFp12CyclotomicSquareDecode.Part4
import Proofs.RISCV64.Generated.SailBlsFp12CyclotomicSquareDecode.Part5
import Proofs.RISCV64.Generated.SailBlsFp12CyclotomicSquareDecode.Part6
import Proofs.RISCV64.Generated.SailBlsFp12CyclotomicSquareDecode.Part7
import Proofs.RISCV64.Generated.SailBlsFp12CyclotomicSquareDecode.Part8
import Proofs.RISCV64.Generated.SailBlsFp12CyclotomicSquareDecode.Part9
import Proofs.RISCV64.Generated.SailBlsFp12CyclotomicSquareDecode.Part10

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp12CyclotomicSquareStarts : List Nat := blsfp12cyclotomicsquareDecodeStarts0 ++ (blsfp12cyclotomicsquareDecodeStarts1 ++ (blsfp12cyclotomicsquareDecodeStarts2 ++ (blsfp12cyclotomicsquareDecodeStarts3 ++ (blsfp12cyclotomicsquareDecodeStarts4 ++ (blsfp12cyclotomicsquareDecodeStarts5 ++ (blsfp12cyclotomicsquareDecodeStarts6 ++ (blsfp12cyclotomicsquareDecodeStarts7 ++ (blsfp12cyclotomicsquareDecodeStarts8 ++ (blsfp12cyclotomicsquareDecodeStarts9 ++ (blsfp12cyclotomicsquareDecodeStarts10))))))))))

theorem blsfp12cyclotomicsquareDecodeStartsComplete : some (List.range Crypto.BlsFp12CyclotomicSquare.riscvInstructions.length) = some checkedBlsFp12CyclotomicSquareStarts := by
  decide +kernel

theorem blsfp12cyclotomicsquareDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp12CyclotomicSquareStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12CyclotomicSquare.riscvInstructions) s off := by
  simp only [checkedBlsFp12CyclotomicSquareStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
  · exact blsfp12cyclotomicsquareDecodePart0 s profile off h0
  · exact blsfp12cyclotomicsquareDecodePart1 s profile off h1
  · exact blsfp12cyclotomicsquareDecodePart2 s profile off h2
  · exact blsfp12cyclotomicsquareDecodePart3 s profile off h3
  · exact blsfp12cyclotomicsquareDecodePart4 s profile off h4
  · exact blsfp12cyclotomicsquareDecodePart5 s profile off h5
  · exact blsfp12cyclotomicsquareDecodePart6 s profile off h6
  · exact blsfp12cyclotomicsquareDecodePart7 s profile off h7
  · exact blsfp12cyclotomicsquareDecodePart8 s profile off h8
  · exact blsfp12cyclotomicsquareDecodePart9 s profile off h9
  · exact blsfp12cyclotomicsquareDecodePart10 s profile off h10

#print axioms blsfp12cyclotomicsquareDecodeStartsComplete
#print axioms blsfp12cyclotomicsquareDecodeAtStarts

end Crypto.RISCV64.SailPort
