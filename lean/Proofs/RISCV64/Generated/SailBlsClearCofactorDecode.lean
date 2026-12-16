import Proofs.RISCV64.Generated.SailBlsClearCofactorDecode.Part0
import Proofs.RISCV64.Generated.SailBlsClearCofactorDecode.Part1
import Proofs.RISCV64.Generated.SailBlsClearCofactorDecode.Part2
import Proofs.RISCV64.Generated.SailBlsClearCofactorDecode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsClearCofactorStarts : List Nat := blsclearcofactorDecodeStarts0 ++ (blsclearcofactorDecodeStarts1 ++ (blsclearcofactorDecodeStarts2 ++ (blsclearcofactorDecodeStarts3)))

theorem blsclearcofactorDecodeStartsComplete : some (List.range Crypto.BlsClearCofactorImage.riscvInstructions.length) = some checkedBlsClearCofactorStarts := by
  decide +kernel

theorem blsclearcofactorDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsClearCofactorStarts) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PointMul.RISCV64.decodeChunk Crypto.BlsClearCofactorImage.riscvInstructions) s off := by
  simp only [checkedBlsClearCofactorStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact blsclearcofactorDecodePart0 s profile off h0
  · exact blsclearcofactorDecodePart1 s profile off h1
  · exact blsclearcofactorDecodePart2 s profile off h2
  · exact blsclearcofactorDecodePart3 s profile off h3

#print axioms blsclearcofactorDecodeStartsComplete
#print axioms blsclearcofactorDecodeAtStarts

end Crypto.RISCV64.SailPort
