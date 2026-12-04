import Proofs.RISCV64.Generated.SailKzgFrAddDecode.Part0
import Proofs.RISCV64.Generated.SailKzgFrAddDecode.Part1
import Proofs.RISCV64.Generated.SailKzgFrAddDecode.Part2
import Proofs.RISCV64.Generated.SailKzgFrAddDecode.Part3
import Proofs.RISCV64.Generated.SailKzgFrAddDecode.Part4
import Proofs.RISCV64.Generated.SailKzgFrAddDecode.Part5
import Proofs.RISCV64.Generated.SailKzgFrAddDecode.Part6
import Proofs.RISCV64.Generated.SailKzgFrAddDecode.Part7

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgFrAddStarts : List Nat := kzgfraddDecodeStarts0 ++ (kzgfraddDecodeStarts1 ++ (kzgfraddDecodeStarts2 ++ (kzgfraddDecodeStarts3 ++ (kzgfraddDecodeStarts4 ++ (kzgfraddDecodeStarts5 ++ (kzgfraddDecodeStarts6 ++ (kzgfraddDecodeStarts7)))))))

theorem kzgfraddDecodeStartsComplete : some (List.range Crypto.Kzg.FrAdd.riscvInstructions.length) = some checkedKzgFrAddStarts := by
  decide +kernel

theorem kzgfraddDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgFrAddStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Kzg.FrAdd.riscvInstructions) s off := by
  simp only [checkedKzgFrAddStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact kzgfraddDecodePart0 s profile off h0
  · exact kzgfraddDecodePart1 s profile off h1
  · exact kzgfraddDecodePart2 s profile off h2
  · exact kzgfraddDecodePart3 s profile off h3
  · exact kzgfraddDecodePart4 s profile off h4
  · exact kzgfraddDecodePart5 s profile off h5
  · exact kzgfraddDecodePart6 s profile off h6
  · exact kzgfraddDecodePart7 s profile off h7

#print axioms kzgfraddDecodeStartsComplete
#print axioms kzgfraddDecodeAtStarts

end Crypto.RISCV64.SailPort
