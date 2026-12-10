import Proofs.RISCV64.Generated.SailBlsG1MulProfileDecode.Part0
import Proofs.RISCV64.Generated.SailBlsG1MulProfileDecode.Part1
import Proofs.RISCV64.Generated.SailBlsG1MulProfileDecode.Part2
import Proofs.RISCV64.Generated.SailBlsG1MulProfileDecode.Part3
import Proofs.RISCV64.Generated.SailBlsG1MulProfileDecode.Part4

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsG1MulProfileStarts : List Nat := blsg1mulprofileDecodeStarts0 ++ (blsg1mulprofileDecodeStarts1 ++ (blsg1mulprofileDecodeStarts2 ++ (blsg1mulprofileDecodeStarts3 ++ (blsg1mulprofileDecodeStarts4))))

theorem blsg1mulprofileDecodeStartsComplete : some (List.range Crypto.BlsG1MulProfileImage.riscvInstructions.length) = some checkedBlsG1MulProfileStarts := by
  decide +kernel

theorem blsg1mulprofileDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsG1MulProfileStarts) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PointMul.RISCV64.decodeChunk Crypto.BlsG1MulProfileImage.riscvInstructions) s off := by
  simp only [checkedBlsG1MulProfileStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4
  · exact blsg1mulprofileDecodePart0 s profile off h0
  · exact blsg1mulprofileDecodePart1 s profile off h1
  · exact blsg1mulprofileDecodePart2 s profile off h2
  · exact blsg1mulprofileDecodePart3 s profile off h3
  · exact blsg1mulprofileDecodePart4 s profile off h4

#print axioms blsg1mulprofileDecodeStartsComplete
#print axioms blsg1mulprofileDecodeAtStarts

end Crypto.RISCV64.SailPort
