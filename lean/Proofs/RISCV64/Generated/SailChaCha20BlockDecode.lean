import Proofs.RISCV64.Generated.SailChaCha20BlockDecode.Part0
import Proofs.RISCV64.Generated.SailChaCha20BlockDecode.Part1
import Proofs.RISCV64.Generated.SailChaCha20BlockDecode.Part2
import Proofs.RISCV64.Generated.SailChaCha20BlockDecode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedChaCha20BlockStarts : List Nat := chacha20blockDecodeStarts0 ++ (chacha20blockDecodeStarts1 ++ (chacha20blockDecodeStarts2 ++ (chacha20blockDecodeStarts3)))

theorem chacha20blockDecodeStartsComplete : some (List.range Crypto.ChaCha20.RISCV64.blockInstructions.length) = some checkedChaCha20BlockStarts := by
  decide +kernel

theorem chacha20blockDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedChaCha20BlockStarts) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s off := by
  simp only [checkedChaCha20BlockStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact chacha20blockDecodePart0 s profile off h0
  · exact chacha20blockDecodePart1 s profile off h1
  · exact chacha20blockDecodePart2 s profile off h2
  · exact chacha20blockDecodePart3 s profile off h3

#print axioms chacha20blockDecodeStartsComplete
#print axioms chacha20blockDecodeAtStarts

end Crypto.RISCV64.SailPort
