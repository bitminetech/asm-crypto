import Proofs.RISCV64.Generated.SailKzgG1LincombDecode.Part0
import Proofs.RISCV64.Generated.SailKzgG1LincombDecode.Part1
import Proofs.RISCV64.Generated.SailKzgG1LincombDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgG1LincombStarts : List Nat := kzgg1lincombDecodeStarts0 ++ (kzgg1lincombDecodeStarts1 ++ (kzgg1lincombDecodeStarts2))

theorem kzgg1lincombDecodeStartsComplete : some (List.range Crypto.Kzg.G1Lincomb.Image.riscvInstructions.length) = some checkedKzgG1LincombStarts := by
  decide +kernel

theorem kzgg1lincombDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgG1LincombStarts) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.P256.PointMul.RISCV64.decodeChunk Crypto.Kzg.G1Lincomb.Image.riscvInstructions) s off := by
  simp only [checkedKzgG1LincombStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact kzgg1lincombDecodePart0 s profile off h0
  · exact kzgg1lincombDecodePart1 s profile off h1
  · exact kzgg1lincombDecodePart2 s profile off h2

#print axioms kzgg1lincombDecodeStartsComplete
#print axioms kzgg1lincombDecodeAtStarts

end Crypto.RISCV64.SailPort
