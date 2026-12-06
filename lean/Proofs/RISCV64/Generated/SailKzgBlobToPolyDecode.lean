import Proofs.RISCV64.Generated.SailKzgBlobToPolyDecode.Part0
import Proofs.RISCV64.Generated.SailKzgBlobToPolyDecode.Part1
import Proofs.RISCV64.Generated.SailKzgBlobToPolyDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgBlobToPolyStarts : List Nat := kzgblobtopolyDecodeStarts0 ++ (kzgblobtopolyDecodeStarts1 ++ (kzgblobtopolyDecodeStarts2))

theorem kzgblobtopolyDecodeStartsComplete : some (List.range Crypto.Kzg.BlobToPoly.riscvInstructions.length) = some checkedKzgBlobToPolyStarts := by
  decide +kernel

theorem kzgblobtopolyDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgBlobToPolyStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.BlobToPoly.riscvInstructions) s off := by
  simp only [checkedKzgBlobToPolyStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact kzgblobtopolyDecodePart0 s profile off h0
  · exact kzgblobtopolyDecodePart1 s profile off h1
  · exact kzgblobtopolyDecodePart2 s profile off h2

#print axioms kzgblobtopolyDecodeStartsComplete
#print axioms kzgblobtopolyDecodeAtStarts

end Crypto.RISCV64.SailPort
