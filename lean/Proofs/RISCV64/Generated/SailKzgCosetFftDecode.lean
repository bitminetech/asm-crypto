import Proofs.RISCV64.Generated.SailKzgCosetFftDecode.Part0
import Proofs.RISCV64.Generated.SailKzgCosetFftDecode.Part1
import Proofs.RISCV64.Generated.SailKzgCosetFftDecode.Part2
import Proofs.RISCV64.Generated.SailKzgCosetFftDecode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedKzgCosetFftStarts : List Nat := kzgcosetfftDecodeStarts0 ++ (kzgcosetfftDecodeStarts1 ++ (kzgcosetfftDecodeStarts2 ++ (kzgcosetfftDecodeStarts3)))

theorem kzgcosetfftDecodeStartsComplete : some (List.range Crypto.Kzg.CosetFft.riscvInstructions.length) = some checkedKzgCosetFftStarts := by
  decide +kernel

theorem kzgcosetfftDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedKzgCosetFftStarts) : (ChunkImageDecodeAt Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.projection Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Crypto.Kzg.CosetFft.riscvInstructions) s off := by
  simp only [checkedKzgCosetFftStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact kzgcosetfftDecodePart0 s profile off h0
  · exact kzgcosetfftDecodePart1 s profile off h1
  · exact kzgcosetfftDecodePart2 s profile off h2
  · exact kzgcosetfftDecodePart3 s profile off h3

#print axioms kzgcosetfftDecodeStartsComplete
#print axioms kzgcosetfftDecodeAtStarts

end Crypto.RISCV64.SailPort
