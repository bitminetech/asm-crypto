import Proofs.RISCV64.Generated.SailKzgFftDecode.Part0
import Proofs.RISCV64.Generated.SailKzgFftDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgFftStarts : List Nat := kzgfftDecodeStarts0 ++ (kzgfftDecodeStarts1)

theorem kzgfftDecodeStartsComplete : some (List.range Crypto.Kzg.Fft.Image.riscvInstructions.length) = some checkedKzgFftStarts := by
  decide +kernel

theorem kzgfftDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgFftStarts) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.Fft.RISCV64.decodeChunk Crypto.Kzg.Fft.Image.riscvInstructions) s off := by
  simp only [checkedKzgFftStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact kzgfftDecodePart0 s profile off h0
  · exact kzgfftDecodePart1 s profile off h1

#print axioms kzgfftDecodeStartsComplete
#print axioms kzgfftDecodeAtStarts

end Crypto.RISCV64.SailPort
