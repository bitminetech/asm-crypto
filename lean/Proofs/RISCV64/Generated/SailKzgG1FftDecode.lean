import Proofs.RISCV64.Generated.SailKzgG1FftDecode.Part0
import Proofs.RISCV64.Generated.SailKzgG1FftDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgG1FftStarts : List Nat := kzgg1fftDecodeStarts0 ++ (kzgg1fftDecodeStarts1)

theorem kzgg1fftDecodeStartsComplete : some (List.range Crypto.Kzg.G1Fft.Image.riscvInstructions.length) = some checkedKzgG1FftStarts := by
  decide +kernel

theorem kzgg1fftDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgG1FftStarts) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.P256.PointMul.RISCV64.decodeChunk Crypto.Kzg.G1Fft.Image.riscvInstructions) s off := by
  simp only [checkedKzgG1FftStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact kzgg1fftDecodePart0 s profile off h0
  · exact kzgg1fftDecodePart1 s profile off h1

#print axioms kzgg1fftDecodeStartsComplete
#print axioms kzgg1fftDecodeAtStarts

end Crypto.RISCV64.SailPort
