import Proofs.RISCV64.Generated.SailKzgFk20Decode.Part0
import Proofs.RISCV64.Generated.SailKzgFk20Decode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgFk20Starts : List Nat := kzgfk20DecodeStarts0 ++ (kzgfk20DecodeStarts1)

theorem kzgfk20DecodeStartsComplete : some (List.range Crypto.Kzg.Fk20.Image.riscvInstructions.length) = some checkedKzgFk20Starts := by
  decide +kernel

theorem kzgfk20DecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgFk20Starts) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.P256.PointMul.RISCV64.decodeChunk Crypto.Kzg.Fk20.Image.riscvInstructions) s off := by
  simp only [checkedKzgFk20Starts, List.mem_append] at h
  rcases h with h0 | h1
  · exact kzgfk20DecodePart0 s profile off h0
  · exact kzgfk20DecodePart1 s profile off h1

#print axioms kzgfk20DecodeStartsComplete
#print axioms kzgfk20DecodeAtStarts

end Crypto.RISCV64.SailPort
