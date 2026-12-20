import Proofs.RISCV64.Generated.SailKzgVerifyCellKzgProofBatchDecode.Part0
import Proofs.RISCV64.Generated.SailKzgVerifyCellKzgProofBatchDecode.Part1
import Proofs.RISCV64.Generated.SailKzgVerifyCellKzgProofBatchDecode.Part2
import Proofs.RISCV64.Generated.SailKzgVerifyCellKzgProofBatchDecode.Part3
import Proofs.RISCV64.Generated.SailKzgVerifyCellKzgProofBatchDecode.Part4
import Proofs.RISCV64.Generated.SailKzgVerifyCellKzgProofBatchDecode.Part5
import Proofs.RISCV64.Generated.SailKzgVerifyCellKzgProofBatchDecode.Part6
import Proofs.RISCV64.Generated.SailKzgVerifyCellKzgProofBatchDecode.Part7
import Proofs.RISCV64.Generated.SailKzgVerifyCellKzgProofBatchDecode.Part8
import Proofs.RISCV64.Generated.SailKzgVerifyCellKzgProofBatchDecode.Part9
import Proofs.RISCV64.Generated.SailKzgVerifyCellKzgProofBatchDecode.Part10
import Proofs.RISCV64.Generated.SailKzgVerifyCellKzgProofBatchDecode.Part11
import Proofs.RISCV64.Generated.SailKzgVerifyCellKzgProofBatchDecode.Part12
import Proofs.RISCV64.Generated.SailKzgVerifyCellKzgProofBatchDecode.Part13
import Proofs.RISCV64.Generated.SailKzgVerifyCellKzgProofBatchDecode.Part14
import Proofs.RISCV64.Generated.SailKzgVerifyCellKzgProofBatchDecode.Part15
import Proofs.RISCV64.Generated.SailKzgVerifyCellKzgProofBatchDecode.Part16
import Proofs.RISCV64.Generated.SailKzgVerifyCellKzgProofBatchDecode.Part17
import Proofs.RISCV64.Generated.SailKzgVerifyCellKzgProofBatchDecode.Part18
import Proofs.RISCV64.Generated.SailKzgVerifyCellKzgProofBatchDecode.Part19
import Proofs.RISCV64.Generated.SailKzgVerifyCellKzgProofBatchDecode.Part20
import Proofs.RISCV64.Generated.SailKzgVerifyCellKzgProofBatchDecode.Part21
import Proofs.RISCV64.Generated.SailKzgVerifyCellKzgProofBatchDecode.Part22
import Proofs.RISCV64.Generated.SailKzgVerifyCellKzgProofBatchDecode.Part23

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgVerifyCellKzgProofBatchStarts : List Nat := kzgverifycellkzgproofbatchDecodeStarts0 ++ (kzgverifycellkzgproofbatchDecodeStarts1 ++ (kzgverifycellkzgproofbatchDecodeStarts2 ++ (kzgverifycellkzgproofbatchDecodeStarts3 ++ (kzgverifycellkzgproofbatchDecodeStarts4 ++ (kzgverifycellkzgproofbatchDecodeStarts5 ++ (kzgverifycellkzgproofbatchDecodeStarts6 ++ (kzgverifycellkzgproofbatchDecodeStarts7 ++ (kzgverifycellkzgproofbatchDecodeStarts8 ++ (kzgverifycellkzgproofbatchDecodeStarts9 ++ (kzgverifycellkzgproofbatchDecodeStarts10 ++ (kzgverifycellkzgproofbatchDecodeStarts11 ++ (kzgverifycellkzgproofbatchDecodeStarts12 ++ (kzgverifycellkzgproofbatchDecodeStarts13 ++ (kzgverifycellkzgproofbatchDecodeStarts14 ++ (kzgverifycellkzgproofbatchDecodeStarts15 ++ (kzgverifycellkzgproofbatchDecodeStarts16 ++ (kzgverifycellkzgproofbatchDecodeStarts17 ++ (kzgverifycellkzgproofbatchDecodeStarts18 ++ (kzgverifycellkzgproofbatchDecodeStarts19 ++ (kzgverifycellkzgproofbatchDecodeStarts20 ++ (kzgverifycellkzgproofbatchDecodeStarts21 ++ (kzgverifycellkzgproofbatchDecodeStarts22 ++ (kzgverifycellkzgproofbatchDecodeStarts23)))))))))))))))))))))))

theorem kzgverifycellkzgproofbatchDecodeStartsComplete : some (List.range Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions.length) = some checkedKzgVerifyCellKzgProofBatchStarts := by
  decide +kernel

theorem kzgverifycellkzgproofbatchDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgVerifyCellKzgProofBatchStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgVerifyCellKzgProofBatch.Image.riscvInstructions) s off := by
  simp only [checkedKzgVerifyCellKzgProofBatchStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23
  · exact kzgverifycellkzgproofbatchDecodePart0 s profile off h0
  · exact kzgverifycellkzgproofbatchDecodePart1 s profile off h1
  · exact kzgverifycellkzgproofbatchDecodePart2 s profile off h2
  · exact kzgverifycellkzgproofbatchDecodePart3 s profile off h3
  · exact kzgverifycellkzgproofbatchDecodePart4 s profile off h4
  · exact kzgverifycellkzgproofbatchDecodePart5 s profile off h5
  · exact kzgverifycellkzgproofbatchDecodePart6 s profile off h6
  · exact kzgverifycellkzgproofbatchDecodePart7 s profile off h7
  · exact kzgverifycellkzgproofbatchDecodePart8 s profile off h8
  · exact kzgverifycellkzgproofbatchDecodePart9 s profile off h9
  · exact kzgverifycellkzgproofbatchDecodePart10 s profile off h10
  · exact kzgverifycellkzgproofbatchDecodePart11 s profile off h11
  · exact kzgverifycellkzgproofbatchDecodePart12 s profile off h12
  · exact kzgverifycellkzgproofbatchDecodePart13 s profile off h13
  · exact kzgverifycellkzgproofbatchDecodePart14 s profile off h14
  · exact kzgverifycellkzgproofbatchDecodePart15 s profile off h15
  · exact kzgverifycellkzgproofbatchDecodePart16 s profile off h16
  · exact kzgverifycellkzgproofbatchDecodePart17 s profile off h17
  · exact kzgverifycellkzgproofbatchDecodePart18 s profile off h18
  · exact kzgverifycellkzgproofbatchDecodePart19 s profile off h19
  · exact kzgverifycellkzgproofbatchDecodePart20 s profile off h20
  · exact kzgverifycellkzgproofbatchDecodePart21 s profile off h21
  · exact kzgverifycellkzgproofbatchDecodePart22 s profile off h22
  · exact kzgverifycellkzgproofbatchDecodePart23 s profile off h23

#print axioms kzgverifycellkzgproofbatchDecodeStartsComplete
#print axioms kzgverifycellkzgproofbatchDecodeAtStarts

end Crypto.RISCV64.SailPort
