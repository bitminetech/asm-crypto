import Proofs.RISCV64.Generated.SailKzgVerifyKzgProofDecode.Part0
import Proofs.RISCV64.Generated.SailKzgVerifyKzgProofDecode.Part1
import Proofs.RISCV64.Generated.SailKzgVerifyKzgProofDecode.Part2
import Proofs.RISCV64.Generated.SailKzgVerifyKzgProofDecode.Part3
import Proofs.RISCV64.Generated.SailKzgVerifyKzgProofDecode.Part4
import Proofs.RISCV64.Generated.SailKzgVerifyKzgProofDecode.Part5

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgVerifyKzgProofStarts : List Nat := kzgverifykzgproofDecodeStarts0 ++ (kzgverifykzgproofDecodeStarts1 ++ (kzgverifykzgproofDecodeStarts2 ++ (kzgverifykzgproofDecodeStarts3 ++ (kzgverifykzgproofDecodeStarts4 ++ (kzgverifykzgproofDecodeStarts5)))))

theorem kzgverifykzgproofDecodeStartsComplete : some (List.range Crypto.KzgVerifyKzgProof.Image.riscvInstructions.length) = some checkedKzgVerifyKzgProofStarts := by
  decide +kernel

theorem kzgverifykzgproofDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgVerifyKzgProofStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyKzgProof.Image.riscvInstructions) s off := by
  simp only [checkedKzgVerifyKzgProofStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5
  · exact kzgverifykzgproofDecodePart0 s profile off h0
  · exact kzgverifykzgproofDecodePart1 s profile off h1
  · exact kzgverifykzgproofDecodePart2 s profile off h2
  · exact kzgverifykzgproofDecodePart3 s profile off h3
  · exact kzgverifykzgproofDecodePart4 s profile off h4
  · exact kzgverifykzgproofDecodePart5 s profile off h5

#print axioms kzgverifykzgproofDecodeStartsComplete
#print axioms kzgverifykzgproofDecodeAtStarts

end Crypto.RISCV64.SailPort
