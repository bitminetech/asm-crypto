import Proofs.RISCV64.Generated.SailBlsFp12ConjugateDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp12ConjugateDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFp12ConjugateDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp12ConjugateStarts : List Nat := blsfp12conjugateDecodeStarts0 ++ (blsfp12conjugateDecodeStarts1 ++ (blsfp12conjugateDecodeStarts2))

theorem blsfp12conjugateDecodeStartsComplete : some (List.range Crypto.BlsFp12Conjugate.riscvInstructions.length) = some checkedBlsFp12ConjugateStarts := by
  decide +kernel

theorem blsfp12conjugateDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp12ConjugateStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp12Conjugate.riscvInstructions) s off := by
  simp only [checkedBlsFp12ConjugateStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact blsfp12conjugateDecodePart0 s profile off h0
  · exact blsfp12conjugateDecodePart1 s profile off h1
  · exact blsfp12conjugateDecodePart2 s profile off h2

#print axioms blsfp12conjugateDecodeStartsComplete
#print axioms blsfp12conjugateDecodeAtStarts

end Crypto.RISCV64.SailPort
