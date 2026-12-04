import Proofs.RISCV64.Generated.SailModularSubDecode.Part0
import Proofs.RISCV64.Generated.SailModularSubDecode.Part1
import Proofs.RISCV64.Generated.SailModularSubDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedP256ModSubStarts : List Nat := p256modsubDecodeStarts0 ++ (p256modsubDecodeStarts1 ++ (p256modsubDecodeStarts2))

theorem p256modsubDecodeStartsComplete : some (List.range Crypto.P256.ModSub.RISCV64.instructions.length) = some checkedP256ModSubStarts := by
  decide +kernel

theorem p256modsubDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedP256ModSubStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.P256.ModSub.RISCV64.instructions) s off := by
  simp only [checkedP256ModSubStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact p256modsubDecodePart0 s profile off h0
  · exact p256modsubDecodePart1 s profile off h1
  · exact p256modsubDecodePart2 s profile off h2


end Crypto.RISCV64.SailPort
