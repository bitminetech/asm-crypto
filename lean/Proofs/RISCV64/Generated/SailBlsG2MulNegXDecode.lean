import Proofs.RISCV64.Generated.SailBlsG2MulNegXDecode.Part0
import Proofs.RISCV64.Generated.SailBlsG2MulNegXDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsG2MulNegXStarts : List Nat := blsg2mulnegxDecodeStarts0 ++ (blsg2mulnegxDecodeStarts1)

theorem blsg2mulnegxDecodeStartsComplete : some (List.range Crypto.BlsG2MulNegXImage.riscvInstructions.length) = some checkedBlsG2MulNegXStarts := by
  decide +kernel

theorem blsg2mulnegxDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsG2MulNegXStarts) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PointMul.RISCV64.decodeChunk Crypto.BlsG2MulNegXImage.riscvInstructions) s off := by
  simp only [checkedBlsG2MulNegXStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact blsg2mulnegxDecodePart0 s profile off h0
  · exact blsg2mulnegxDecodePart1 s profile off h1

#print axioms blsg2mulnegxDecodeStartsComplete
#print axioms blsg2mulnegxDecodeAtStarts

end Crypto.RISCV64.SailPort
