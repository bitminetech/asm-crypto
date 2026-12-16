import Proofs.RISCV64.Generated.SailBlsG2MulProfileDecode.Part0
import Proofs.RISCV64.Generated.SailBlsG2MulProfileDecode.Part1
import Proofs.RISCV64.Generated.SailBlsG2MulProfileDecode.Part2
import Proofs.RISCV64.Generated.SailBlsG2MulProfileDecode.Part3
import Proofs.RISCV64.Generated.SailBlsG2MulProfileDecode.Part4

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsG2MulProfileStarts : List Nat := blsg2mulprofileDecodeStarts0 ++ (blsg2mulprofileDecodeStarts1 ++ (blsg2mulprofileDecodeStarts2 ++ (blsg2mulprofileDecodeStarts3 ++ (blsg2mulprofileDecodeStarts4))))

theorem blsg2mulprofileDecodeStartsComplete : some (List.range Crypto.BlsG2MulProfileImage.riscvInstructions.length) = some checkedBlsG2MulProfileStarts := by
  decide +kernel

theorem blsg2mulprofileDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsG2MulProfileStarts) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PointMul.RISCV64.decodeChunk Crypto.BlsG2MulProfileImage.riscvInstructions) s off := by
  simp only [checkedBlsG2MulProfileStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4
  · exact blsg2mulprofileDecodePart0 s profile off h0
  · exact blsg2mulprofileDecodePart1 s profile off h1
  · exact blsg2mulprofileDecodePart2 s profile off h2
  · exact blsg2mulprofileDecodePart3 s profile off h3
  · exact blsg2mulprofileDecodePart4 s profile off h4

#print axioms blsg2mulprofileDecodeStartsComplete
#print axioms blsg2mulprofileDecodeAtStarts

end Crypto.RISCV64.SailPort
