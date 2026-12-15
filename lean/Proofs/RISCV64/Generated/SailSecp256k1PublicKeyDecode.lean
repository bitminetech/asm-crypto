import Proofs.RISCV64.Generated.SailSecp256k1PublicKeyDecode.Part0
import Proofs.RISCV64.Generated.SailSecp256k1PublicKeyDecode.Part1
import Proofs.RISCV64.Generated.SailSecp256k1PublicKeyDecode.Part2
import Proofs.RISCV64.Generated.SailSecp256k1PublicKeyDecode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSecp256k1PublicKeyStarts : List Nat := secp256k1publickeyDecodeStarts0 ++ (secp256k1publickeyDecodeStarts1 ++ (secp256k1publickeyDecodeStarts2 ++ (secp256k1publickeyDecodeStarts3)))

theorem secp256k1publickeyDecodeStartsComplete : some (List.range Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions.length) = some checkedSecp256k1PublicKeyStarts := by
  decide +kernel

theorem secp256k1publickeyDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSecp256k1PublicKeyStarts) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.Secp256k1.PublicKey.RISCV64.decodeChunk Crypto.Secp256k1.PublicKeyImage.RISCV64.instructions) s off := by
  simp only [checkedSecp256k1PublicKeyStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact secp256k1publickeyDecodePart0 s profile off h0
  · exact secp256k1publickeyDecodePart1 s profile off h1
  · exact secp256k1publickeyDecodePart2 s profile off h2
  · exact secp256k1publickeyDecodePart3 s profile off h3

#print axioms secp256k1publickeyDecodeStartsComplete
#print axioms secp256k1publickeyDecodeAtStarts

end Crypto.RISCV64.SailPort
