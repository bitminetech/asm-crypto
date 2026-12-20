import Proofs.RISCV64.Generated.SailKzgVerifyBlobKzgProofBatchDecode.Part0
import Proofs.RISCV64.Generated.SailKzgVerifyBlobKzgProofBatchDecode.Part1
import Proofs.RISCV64.Generated.SailKzgVerifyBlobKzgProofBatchDecode.Part2
import Proofs.RISCV64.Generated.SailKzgVerifyBlobKzgProofBatchDecode.Part3
import Proofs.RISCV64.Generated.SailKzgVerifyBlobKzgProofBatchDecode.Part4
import Proofs.RISCV64.Generated.SailKzgVerifyBlobKzgProofBatchDecode.Part5
import Proofs.RISCV64.Generated.SailKzgVerifyBlobKzgProofBatchDecode.Part6
import Proofs.RISCV64.Generated.SailKzgVerifyBlobKzgProofBatchDecode.Part7
import Proofs.RISCV64.Generated.SailKzgVerifyBlobKzgProofBatchDecode.Part8
import Proofs.RISCV64.Generated.SailKzgVerifyBlobKzgProofBatchDecode.Part9
import Proofs.RISCV64.Generated.SailKzgVerifyBlobKzgProofBatchDecode.Part10
import Proofs.RISCV64.Generated.SailKzgVerifyBlobKzgProofBatchDecode.Part11
import Proofs.RISCV64.Generated.SailKzgVerifyBlobKzgProofBatchDecode.Part12
import Proofs.RISCV64.Generated.SailKzgVerifyBlobKzgProofBatchDecode.Part13
import Proofs.RISCV64.Generated.SailKzgVerifyBlobKzgProofBatchDecode.Part14
import Proofs.RISCV64.Generated.SailKzgVerifyBlobKzgProofBatchDecode.Part15
import Proofs.RISCV64.Generated.SailKzgVerifyBlobKzgProofBatchDecode.Part16
import Proofs.RISCV64.Generated.SailKzgVerifyBlobKzgProofBatchDecode.Part17
import Proofs.RISCV64.Generated.SailKzgVerifyBlobKzgProofBatchDecode.Part18
import Proofs.RISCV64.Generated.SailKzgVerifyBlobKzgProofBatchDecode.Part19
import Proofs.RISCV64.Generated.SailKzgVerifyBlobKzgProofBatchDecode.Part20
import Proofs.RISCV64.Generated.SailKzgVerifyBlobKzgProofBatchDecode.Part21
import Proofs.RISCV64.Generated.SailKzgVerifyBlobKzgProofBatchDecode.Part22
import Proofs.RISCV64.Generated.SailKzgVerifyBlobKzgProofBatchDecode.Part23

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgVerifyBlobKzgProofBatchStarts : List Nat := kzgverifyblobkzgproofbatchDecodeStarts0 ++ (kzgverifyblobkzgproofbatchDecodeStarts1 ++ (kzgverifyblobkzgproofbatchDecodeStarts2 ++ (kzgverifyblobkzgproofbatchDecodeStarts3 ++ (kzgverifyblobkzgproofbatchDecodeStarts4 ++ (kzgverifyblobkzgproofbatchDecodeStarts5 ++ (kzgverifyblobkzgproofbatchDecodeStarts6 ++ (kzgverifyblobkzgproofbatchDecodeStarts7 ++ (kzgverifyblobkzgproofbatchDecodeStarts8 ++ (kzgverifyblobkzgproofbatchDecodeStarts9 ++ (kzgverifyblobkzgproofbatchDecodeStarts10 ++ (kzgverifyblobkzgproofbatchDecodeStarts11 ++ (kzgverifyblobkzgproofbatchDecodeStarts12 ++ (kzgverifyblobkzgproofbatchDecodeStarts13 ++ (kzgverifyblobkzgproofbatchDecodeStarts14 ++ (kzgverifyblobkzgproofbatchDecodeStarts15 ++ (kzgverifyblobkzgproofbatchDecodeStarts16 ++ (kzgverifyblobkzgproofbatchDecodeStarts17 ++ (kzgverifyblobkzgproofbatchDecodeStarts18 ++ (kzgverifyblobkzgproofbatchDecodeStarts19 ++ (kzgverifyblobkzgproofbatchDecodeStarts20 ++ (kzgverifyblobkzgproofbatchDecodeStarts21 ++ (kzgverifyblobkzgproofbatchDecodeStarts22 ++ (kzgverifyblobkzgproofbatchDecodeStarts23)))))))))))))))))))))))

theorem kzgverifyblobkzgproofbatchDecodeStartsComplete : some (List.range Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions.length) = some checkedKzgVerifyBlobKzgProofBatchStarts := by
  decide +kernel

theorem kzgverifyblobkzgproofbatchDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgVerifyBlobKzgProofBatchStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyBlobKzgProofBatch.Image.riscvInstructions) s off := by
  simp only [checkedKzgVerifyBlobKzgProofBatchStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23
  · exact kzgverifyblobkzgproofbatchDecodePart0 s profile off h0
  · exact kzgverifyblobkzgproofbatchDecodePart1 s profile off h1
  · exact kzgverifyblobkzgproofbatchDecodePart2 s profile off h2
  · exact kzgverifyblobkzgproofbatchDecodePart3 s profile off h3
  · exact kzgverifyblobkzgproofbatchDecodePart4 s profile off h4
  · exact kzgverifyblobkzgproofbatchDecodePart5 s profile off h5
  · exact kzgverifyblobkzgproofbatchDecodePart6 s profile off h6
  · exact kzgverifyblobkzgproofbatchDecodePart7 s profile off h7
  · exact kzgverifyblobkzgproofbatchDecodePart8 s profile off h8
  · exact kzgverifyblobkzgproofbatchDecodePart9 s profile off h9
  · exact kzgverifyblobkzgproofbatchDecodePart10 s profile off h10
  · exact kzgverifyblobkzgproofbatchDecodePart11 s profile off h11
  · exact kzgverifyblobkzgproofbatchDecodePart12 s profile off h12
  · exact kzgverifyblobkzgproofbatchDecodePart13 s profile off h13
  · exact kzgverifyblobkzgproofbatchDecodePart14 s profile off h14
  · exact kzgverifyblobkzgproofbatchDecodePart15 s profile off h15
  · exact kzgverifyblobkzgproofbatchDecodePart16 s profile off h16
  · exact kzgverifyblobkzgproofbatchDecodePart17 s profile off h17
  · exact kzgverifyblobkzgproofbatchDecodePart18 s profile off h18
  · exact kzgverifyblobkzgproofbatchDecodePart19 s profile off h19
  · exact kzgverifyblobkzgproofbatchDecodePart20 s profile off h20
  · exact kzgverifyblobkzgproofbatchDecodePart21 s profile off h21
  · exact kzgverifyblobkzgproofbatchDecodePart22 s profile off h22
  · exact kzgverifyblobkzgproofbatchDecodePart23 s profile off h23

#print axioms kzgverifyblobkzgproofbatchDecodeStartsComplete
#print axioms kzgverifyblobkzgproofbatchDecodeAtStarts

end Crypto.RISCV64.SailPort
