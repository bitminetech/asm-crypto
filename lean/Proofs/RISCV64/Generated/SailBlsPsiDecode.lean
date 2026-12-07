import Proofs.RISCV64.Generated.SailBlsPsiDecode.Part0
import Proofs.RISCV64.Generated.SailBlsPsiDecode.Part1
import Proofs.RISCV64.Generated.SailBlsPsiDecode.Part2
import Proofs.RISCV64.Generated.SailBlsPsiDecode.Part3
import Proofs.RISCV64.Generated.SailBlsPsiDecode.Part4
import Proofs.RISCV64.Generated.SailBlsPsiDecode.Part5
import Proofs.RISCV64.Generated.SailBlsPsiDecode.Part6

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsPsiStarts : List Nat := blspsiDecodeStarts0 ++ (blspsiDecodeStarts1 ++ (blspsiDecodeStarts2 ++ (blspsiDecodeStarts3 ++ (blspsiDecodeStarts4 ++ (blspsiDecodeStarts5 ++ (blspsiDecodeStarts6))))))

theorem blspsiDecodeStartsComplete : some (List.range Crypto.BlsPsi.riscvInstructions.length) = some checkedBlsPsiStarts := by
  decide +kernel

theorem blspsiDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsPsiStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsPsi.riscvInstructions) s off := by
  simp only [checkedBlsPsiStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · exact blspsiDecodePart0 s profile off h0
  · exact blspsiDecodePart1 s profile off h1
  · exact blspsiDecodePart2 s profile off h2
  · exact blspsiDecodePart3 s profile off h3
  · exact blspsiDecodePart4 s profile off h4
  · exact blspsiDecodePart5 s profile off h5
  · exact blspsiDecodePart6 s profile off h6

#print axioms blspsiDecodeStartsComplete
#print axioms blspsiDecodeAtStarts

end Crypto.RISCV64.SailPort
