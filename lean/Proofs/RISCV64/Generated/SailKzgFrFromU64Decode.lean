import Proofs.RISCV64.Generated.SailKzgFrFromU64Decode.Part0
import Proofs.RISCV64.Generated.SailKzgFrFromU64Decode.Part1
import Proofs.RISCV64.Generated.SailKzgFrFromU64Decode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgFrFromU64Starts : List Nat := kzgfrfromu64DecodeStarts0 ++ (kzgfrfromu64DecodeStarts1 ++ (kzgfrfromu64DecodeStarts2))

theorem kzgfrfromu64DecodeStartsComplete : some (List.range Crypto.Kzg.FrFromU64.riscvInstructions.length) = some checkedKzgFrFromU64Starts := by
  decide +kernel

theorem kzgfrfromu64DecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgFrFromU64Starts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s off := by
  simp only [checkedKzgFrFromU64Starts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact kzgfrfromu64DecodePart0 s profile off h0
  · exact kzgfrfromu64DecodePart1 s profile off h1
  · exact kzgfrfromu64DecodePart2 s profile off h2

#print axioms kzgfrfromu64DecodeStartsComplete
#print axioms kzgfrfromu64DecodeAtStarts

end Crypto.RISCV64.SailPort
