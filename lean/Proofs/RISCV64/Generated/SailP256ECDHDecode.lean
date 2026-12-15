import Proofs.RISCV64.Generated.SailP256ECDHDecode.Part0
import Proofs.RISCV64.Generated.SailP256ECDHDecode.Part1
import Proofs.RISCV64.Generated.SailP256ECDHDecode.Part2
import Proofs.RISCV64.Generated.SailP256ECDHDecode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedP256ECDHStarts : List Nat := p256ecdhDecodeStarts0 ++ (p256ecdhDecodeStarts1 ++ (p256ecdhDecodeStarts2 ++ (p256ecdhDecodeStarts3)))

theorem p256ecdhDecodeStartsComplete : some (List.range Crypto.P256.ECDHImage.RISCV64.instructions.length) = some checkedP256ECDHStarts := by
  decide +kernel

theorem p256ecdhDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedP256ECDHStarts) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.ECDH.RISCV64.decodeChunk Crypto.P256.ECDHImage.RISCV64.instructions) s off := by
  simp only [checkedP256ECDHStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact p256ecdhDecodePart0 s profile off h0
  · exact p256ecdhDecodePart1 s profile off h1
  · exact p256ecdhDecodePart2 s profile off h2
  · exact p256ecdhDecodePart3 s profile off h3

#print axioms p256ecdhDecodeStartsComplete
#print axioms p256ecdhDecodeAtStarts

end Crypto.RISCV64.SailPort
