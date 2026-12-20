import Proofs.RISCV64.Generated.SailKzgRecoverCellsAndKzgProofsDecode.Part0
import Proofs.RISCV64.Generated.SailKzgRecoverCellsAndKzgProofsDecode.Part1
import Proofs.RISCV64.Generated.SailKzgRecoverCellsAndKzgProofsDecode.Part2
import Proofs.RISCV64.Generated.SailKzgRecoverCellsAndKzgProofsDecode.Part3
import Proofs.RISCV64.Generated.SailKzgRecoverCellsAndKzgProofsDecode.Part4
import Proofs.RISCV64.Generated.SailKzgRecoverCellsAndKzgProofsDecode.Part5
import Proofs.RISCV64.Generated.SailKzgRecoverCellsAndKzgProofsDecode.Part6
import Proofs.RISCV64.Generated.SailKzgRecoverCellsAndKzgProofsDecode.Part7
import Proofs.RISCV64.Generated.SailKzgRecoverCellsAndKzgProofsDecode.Part8
import Proofs.RISCV64.Generated.SailKzgRecoverCellsAndKzgProofsDecode.Part9
import Proofs.RISCV64.Generated.SailKzgRecoverCellsAndKzgProofsDecode.Part10
import Proofs.RISCV64.Generated.SailKzgRecoverCellsAndKzgProofsDecode.Part11
import Proofs.RISCV64.Generated.SailKzgRecoverCellsAndKzgProofsDecode.Part12
import Proofs.RISCV64.Generated.SailKzgRecoverCellsAndKzgProofsDecode.Part13
import Proofs.RISCV64.Generated.SailKzgRecoverCellsAndKzgProofsDecode.Part14
import Proofs.RISCV64.Generated.SailKzgRecoverCellsAndKzgProofsDecode.Part15
import Proofs.RISCV64.Generated.SailKzgRecoverCellsAndKzgProofsDecode.Part16
import Proofs.RISCV64.Generated.SailKzgRecoverCellsAndKzgProofsDecode.Part17
import Proofs.RISCV64.Generated.SailKzgRecoverCellsAndKzgProofsDecode.Part18
import Proofs.RISCV64.Generated.SailKzgRecoverCellsAndKzgProofsDecode.Part19
import Proofs.RISCV64.Generated.SailKzgRecoverCellsAndKzgProofsDecode.Part20
import Proofs.RISCV64.Generated.SailKzgRecoverCellsAndKzgProofsDecode.Part21

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgRecoverCellsAndKzgProofsStarts : List Nat := kzgrecovercellsandkzgproofsDecodeStarts0 ++ (kzgrecovercellsandkzgproofsDecodeStarts1 ++ (kzgrecovercellsandkzgproofsDecodeStarts2 ++ (kzgrecovercellsandkzgproofsDecodeStarts3 ++ (kzgrecovercellsandkzgproofsDecodeStarts4 ++ (kzgrecovercellsandkzgproofsDecodeStarts5 ++ (kzgrecovercellsandkzgproofsDecodeStarts6 ++ (kzgrecovercellsandkzgproofsDecodeStarts7 ++ (kzgrecovercellsandkzgproofsDecodeStarts8 ++ (kzgrecovercellsandkzgproofsDecodeStarts9 ++ (kzgrecovercellsandkzgproofsDecodeStarts10 ++ (kzgrecovercellsandkzgproofsDecodeStarts11 ++ (kzgrecovercellsandkzgproofsDecodeStarts12 ++ (kzgrecovercellsandkzgproofsDecodeStarts13 ++ (kzgrecovercellsandkzgproofsDecodeStarts14 ++ (kzgrecovercellsandkzgproofsDecodeStarts15 ++ (kzgrecovercellsandkzgproofsDecodeStarts16 ++ (kzgrecovercellsandkzgproofsDecodeStarts17 ++ (kzgrecovercellsandkzgproofsDecodeStarts18 ++ (kzgrecovercellsandkzgproofsDecodeStarts19 ++ (kzgrecovercellsandkzgproofsDecodeStarts20 ++ (kzgrecovercellsandkzgproofsDecodeStarts21)))))))))))))))))))))

theorem kzgrecovercellsandkzgproofsDecodeStartsComplete : some (List.range Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions.length) = some checkedKzgRecoverCellsAndKzgProofsStarts := by
  decide +kernel

theorem kzgrecovercellsandkzgproofsDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgRecoverCellsAndKzgProofsStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.KzgRecoverCellsAndKzgProofs.Image.riscvInstructions) s off := by
  simp only [checkedKzgRecoverCellsAndKzgProofsStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21
  · exact kzgrecovercellsandkzgproofsDecodePart0 s profile off h0
  · exact kzgrecovercellsandkzgproofsDecodePart1 s profile off h1
  · exact kzgrecovercellsandkzgproofsDecodePart2 s profile off h2
  · exact kzgrecovercellsandkzgproofsDecodePart3 s profile off h3
  · exact kzgrecovercellsandkzgproofsDecodePart4 s profile off h4
  · exact kzgrecovercellsandkzgproofsDecodePart5 s profile off h5
  · exact kzgrecovercellsandkzgproofsDecodePart6 s profile off h6
  · exact kzgrecovercellsandkzgproofsDecodePart7 s profile off h7
  · exact kzgrecovercellsandkzgproofsDecodePart8 s profile off h8
  · exact kzgrecovercellsandkzgproofsDecodePart9 s profile off h9
  · exact kzgrecovercellsandkzgproofsDecodePart10 s profile off h10
  · exact kzgrecovercellsandkzgproofsDecodePart11 s profile off h11
  · exact kzgrecovercellsandkzgproofsDecodePart12 s profile off h12
  · exact kzgrecovercellsandkzgproofsDecodePart13 s profile off h13
  · exact kzgrecovercellsandkzgproofsDecodePart14 s profile off h14
  · exact kzgrecovercellsandkzgproofsDecodePart15 s profile off h15
  · exact kzgrecovercellsandkzgproofsDecodePart16 s profile off h16
  · exact kzgrecovercellsandkzgproofsDecodePart17 s profile off h17
  · exact kzgrecovercellsandkzgproofsDecodePart18 s profile off h18
  · exact kzgrecovercellsandkzgproofsDecodePart19 s profile off h19
  · exact kzgrecovercellsandkzgproofsDecodePart20 s profile off h20
  · exact kzgrecovercellsandkzgproofsDecodePart21 s profile off h21

#print axioms kzgrecovercellsandkzgproofsDecodeStartsComplete
#print axioms kzgrecovercellsandkzgproofsDecodeAtStarts

end Crypto.RISCV64.SailPort
