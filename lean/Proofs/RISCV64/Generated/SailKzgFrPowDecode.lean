import Proofs.RISCV64.Generated.SailKzgFrPowDecode.Part0
import Proofs.RISCV64.Generated.SailKzgFrPowDecode.Part1
import Proofs.RISCV64.Generated.SailKzgFrPowDecode.Part2
import Proofs.RISCV64.Generated.SailKzgFrPowDecode.Part3
import Proofs.RISCV64.Generated.SailKzgFrPowDecode.Part4
import Proofs.RISCV64.Generated.SailKzgFrPowDecode.Part5
import Proofs.RISCV64.Generated.SailKzgFrPowDecode.Part6

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgFrPowStarts : List Nat := kzgfrpowDecodeStarts0 ++ (kzgfrpowDecodeStarts1 ++ (kzgfrpowDecodeStarts2 ++ (kzgfrpowDecodeStarts3 ++ (kzgfrpowDecodeStarts4 ++ (kzgfrpowDecodeStarts5 ++ (kzgfrpowDecodeStarts6))))))

theorem kzgfrpowDecodeStartsComplete : some (List.range Crypto.Kzg.FrPow.riscvInstructions.length) = some checkedKzgFrPowStarts := by
  decide +kernel

theorem kzgfrpowDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgFrPowStarts) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrPow.RISCV64.decodeChunk Crypto.Kzg.FrPow.riscvInstructions) s off := by
  simp only [checkedKzgFrPowStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · exact kzgfrpowDecodePart0 s profile off h0
  · exact kzgfrpowDecodePart1 s profile off h1
  · exact kzgfrpowDecodePart2 s profile off h2
  · exact kzgfrpowDecodePart3 s profile off h3
  · exact kzgfrpowDecodePart4 s profile off h4
  · exact kzgfrpowDecodePart5 s profile off h5
  · exact kzgfrpowDecodePart6 s profile off h6

#print axioms kzgfrpowDecodeStartsComplete
#print axioms kzgfrpowDecodeAtStarts

end Crypto.RISCV64.SailPort
