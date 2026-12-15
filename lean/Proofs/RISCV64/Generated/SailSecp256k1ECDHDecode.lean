import Proofs.RISCV64.Generated.SailSecp256k1ECDHDecode.Part0
import Proofs.RISCV64.Generated.SailSecp256k1ECDHDecode.Part1
import Proofs.RISCV64.Generated.SailSecp256k1ECDHDecode.Part2
import Proofs.RISCV64.Generated.SailSecp256k1ECDHDecode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSecp256k1ECDHStarts : List Nat := secp256k1ecdhDecodeStarts0 ++ (secp256k1ecdhDecodeStarts1 ++ (secp256k1ecdhDecodeStarts2 ++ (secp256k1ecdhDecodeStarts3)))

theorem secp256k1ecdhDecodeStartsComplete : some (List.range Crypto.Secp256k1.ECDHImage.RISCV64.instructions.length) = some checkedSecp256k1ECDHStarts := by
  decide +kernel

theorem secp256k1ecdhDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSecp256k1ECDHStarts) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.ECDH.RISCV64.decodeChunk Crypto.Secp256k1.ECDHImage.RISCV64.instructions) s off := by
  simp only [checkedSecp256k1ECDHStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact secp256k1ecdhDecodePart0 s profile off h0
  · exact secp256k1ecdhDecodePart1 s profile off h1
  · exact secp256k1ecdhDecodePart2 s profile off h2
  · exact secp256k1ecdhDecodePart3 s profile off h3

#print axioms secp256k1ecdhDecodeStartsComplete
#print axioms secp256k1ecdhDecodeAtStarts

end Crypto.RISCV64.SailPort
