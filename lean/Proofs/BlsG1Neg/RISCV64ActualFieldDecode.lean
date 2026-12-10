import Proofs.BlsG1Neg.RISCV64ActualFieldDecode.Part0
import Proofs.BlsG1Neg.RISCV64ActualFieldDecode.Part1
import Proofs.BlsG1Neg.RISCV64ActualFieldDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedG1NegActualFieldStarts : List Nat := g1negactualfieldDecodeStarts0 ++ (g1negactualfieldDecodeStarts1 ++ (g1negactualfieldDecodeStarts2))

theorem g1negactualfieldDecodeStartsComplete : some (List.range Crypto.BlsFpNeg.StandardImage.riscvInstructions.length) = some checkedG1NegActualFieldStarts := by
  decide +kernel

theorem g1negactualfieldDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedG1NegActualFieldStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpNeg.StandardImage.riscvInstructions) s off := by
  simp only [checkedG1NegActualFieldStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact g1negactualfieldDecodePart0 s profile off h0
  · exact g1negactualfieldDecodePart1 s profile off h1
  · exact g1negactualfieldDecodePart2 s profile off h2

#print axioms g1negactualfieldDecodeStartsComplete
#print axioms g1negactualfieldDecodeAtStarts

end Crypto.RISCV64.SailPort
