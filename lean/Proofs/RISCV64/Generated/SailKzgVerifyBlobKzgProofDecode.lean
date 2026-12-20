import Proofs.RISCV64.Generated.SailKzgVerifyBlobKzgProofDecode.Part0
import Proofs.RISCV64.Generated.SailKzgVerifyBlobKzgProofDecode.Part1
import Proofs.RISCV64.Generated.SailKzgVerifyBlobKzgProofDecode.Part2
import Proofs.RISCV64.Generated.SailKzgVerifyBlobKzgProofDecode.Part3
import Proofs.RISCV64.Generated.SailKzgVerifyBlobKzgProofDecode.Part4
import Proofs.RISCV64.Generated.SailKzgVerifyBlobKzgProofDecode.Part5
import Proofs.RISCV64.Generated.SailKzgVerifyBlobKzgProofDecode.Part6

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgVerifyBlobKzgProofStarts : List Nat := kzgverifyblobkzgproofDecodeStarts0 ++ (kzgverifyblobkzgproofDecodeStarts1 ++ (kzgverifyblobkzgproofDecodeStarts2 ++ (kzgverifyblobkzgproofDecodeStarts3 ++ (kzgverifyblobkzgproofDecodeStarts4 ++ (kzgverifyblobkzgproofDecodeStarts5 ++ (kzgverifyblobkzgproofDecodeStarts6))))))

theorem kzgverifyblobkzgproofDecodeStartsComplete : some (List.range Crypto.KzgVerifyBlobKzgProof.Image.riscvInstructions.length) = some checkedKzgVerifyBlobKzgProofStarts := by
  decide +kernel

theorem kzgverifyblobkzgproofDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgVerifyBlobKzgProofStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProof.Image.riscvInstructions) s off := by
  simp only [checkedKzgVerifyBlobKzgProofStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · exact kzgverifyblobkzgproofDecodePart0 s profile off h0
  · exact kzgverifyblobkzgproofDecodePart1 s profile off h1
  · exact kzgverifyblobkzgproofDecodePart2 s profile off h2
  · exact kzgverifyblobkzgproofDecodePart3 s profile off h3
  · exact kzgverifyblobkzgproofDecodePart4 s profile off h4
  · exact kzgverifyblobkzgproofDecodePart5 s profile off h5
  · exact kzgverifyblobkzgproofDecodePart6 s profile off h6

#print axioms kzgverifyblobkzgproofDecodeStartsComplete
#print axioms kzgverifyblobkzgproofDecodeAtStarts

end Crypto.RISCV64.SailPort
