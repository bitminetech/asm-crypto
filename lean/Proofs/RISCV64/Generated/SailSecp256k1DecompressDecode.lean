import Proofs.RISCV64.Generated.SailSecp256k1DecompressDecode.Part0
import Proofs.RISCV64.Generated.SailSecp256k1DecompressDecode.Part1
import Proofs.RISCV64.Generated.SailSecp256k1DecompressDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSecp256k1DecompressStarts : List Nat := secp256k1decompressDecodeStarts0 ++ (secp256k1decompressDecodeStarts1 ++ (secp256k1decompressDecodeStarts2))

theorem secp256k1decompressDecodeStartsComplete : some (List.range Crypto.Secp256k1.DecompressImage.RISCV64.instructions.length) = some checkedSecp256k1DecompressStarts := by
  decide +kernel

theorem secp256k1decompressDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSecp256k1DecompressStarts) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.Decompress.RISCV64.decodeChunk Crypto.Secp256k1.DecompressImage.RISCV64.instructions) s off := by
  simp only [checkedSecp256k1DecompressStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact secp256k1decompressDecodePart0 s profile off h0
  · exact secp256k1decompressDecodePart1 s profile off h1
  · exact secp256k1decompressDecodePart2 s profile off h2

#print axioms secp256k1decompressDecodeStartsComplete
#print axioms secp256k1decompressDecodeAtStarts

end Crypto.RISCV64.SailPort
