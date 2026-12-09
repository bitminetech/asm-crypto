import Proofs.RISCV64.Generated.SailP256PublicKeyDecode.Part0
import Proofs.RISCV64.Generated.SailP256PublicKeyDecode.Part1
import Proofs.RISCV64.Generated.SailP256PublicKeyDecode.Part2
import Proofs.RISCV64.Generated.SailP256PublicKeyDecode.Part3
import Proofs.RISCV64.Generated.SailP256PublicKeyDecode.Part4

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedP256PublicKeyStarts : List Nat := p256publickeyDecodeStarts0 ++ (p256publickeyDecodeStarts1 ++ (p256publickeyDecodeStarts2 ++ (p256publickeyDecodeStarts3 ++ (p256publickeyDecodeStarts4))))

theorem p256publickeyDecodeStartsComplete : some (List.range Crypto.P256.PublicKeyImage.RISCV64.instructions.length) = some checkedP256PublicKeyStarts := by
  decide +kernel

theorem p256publickeyDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedP256PublicKeyStarts) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PublicKey.RISCV64.decodeChunk Crypto.P256.PublicKeyImage.RISCV64.instructions) s off := by
  simp only [checkedP256PublicKeyStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4
  · exact p256publickeyDecodePart0 s profile off h0
  · exact p256publickeyDecodePart1 s profile off h1
  · exact p256publickeyDecodePart2 s profile off h2
  · exact p256publickeyDecodePart3 s profile off h3
  · exact p256publickeyDecodePart4 s profile off h4

#print axioms p256publickeyDecodeStartsComplete
#print axioms p256publickeyDecodeAtStarts

end Crypto.RISCV64.SailPort
