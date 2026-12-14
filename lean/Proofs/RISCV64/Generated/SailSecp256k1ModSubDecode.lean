import Proofs.RISCV64.Generated.SailSecp256k1ModSubDecode.Part0
import Proofs.RISCV64.Generated.SailSecp256k1ModSubDecode.Part1
import Proofs.RISCV64.Generated.SailSecp256k1ModSubDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSecp256k1ModSubStarts : List Nat := secp256k1modsubDecodeStarts0 ++ (secp256k1modsubDecodeStarts1 ++ (secp256k1modsubDecodeStarts2))

theorem secp256k1modsubDecodeStartsComplete : some (List.range Crypto.Secp256k1.ModSub.RISCV64.instructions.length) = some checkedSecp256k1ModSubStarts := by
  decide +kernel

theorem secp256k1modsubDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSecp256k1ModSubStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Secp256k1.ModSub.RISCV64.instructions) s off := by
  simp only [checkedSecp256k1ModSubStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact secp256k1modsubDecodePart0 s profile off h0
  · exact secp256k1modsubDecodePart1 s profile off h1
  · exact secp256k1modsubDecodePart2 s profile off h2

#print axioms secp256k1modsubDecodeStartsComplete
#print axioms secp256k1modsubDecodeAtStarts

end Crypto.RISCV64.SailPort
