import Proofs.RISCV64.Generated.SailBlsPairingCheckDecode.Part0
import Proofs.RISCV64.Generated.SailBlsPairingCheckDecode.Part1
import Proofs.RISCV64.Generated.SailBlsPairingCheckDecode.Part2
import Proofs.RISCV64.Generated.SailBlsPairingCheckDecode.Part3
import Proofs.RISCV64.Generated.SailBlsPairingCheckDecode.Part4
import Proofs.RISCV64.Generated.SailBlsPairingCheckDecode.Part5
import Proofs.RISCV64.Generated.SailBlsPairingCheckDecode.Part6
import Proofs.RISCV64.Generated.SailBlsPairingCheckDecode.Part7

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsPairingCheckStarts : List Nat := blspairingcheckDecodeStarts0 ++ (blspairingcheckDecodeStarts1 ++ (blspairingcheckDecodeStarts2 ++ (blspairingcheckDecodeStarts3 ++ (blspairingcheckDecodeStarts4 ++ (blspairingcheckDecodeStarts5 ++ (blspairingcheckDecodeStarts6 ++ (blspairingcheckDecodeStarts7)))))))

theorem blspairingcheckDecodeStartsComplete : some (List.range Crypto.BlsPairingCheck.Image.riscvInstructions.length) = some checkedBlsPairingCheckStarts := by
  decide +kernel

theorem blspairingcheckDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsPairingCheckStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsPairingCheck.Image.riscvInstructions) s off := by
  simp only [checkedBlsPairingCheckStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact blspairingcheckDecodePart0 s profile off h0
  · exact blspairingcheckDecodePart1 s profile off h1
  · exact blspairingcheckDecodePart2 s profile off h2
  · exact blspairingcheckDecodePart3 s profile off h3
  · exact blspairingcheckDecodePart4 s profile off h4
  · exact blspairingcheckDecodePart5 s profile off h5
  · exact blspairingcheckDecodePart6 s profile off h6
  · exact blspairingcheckDecodePart7 s profile off h7

#print axioms blspairingcheckDecodeStartsComplete
#print axioms blspairingcheckDecodeAtStarts

end Crypto.RISCV64.SailPort
