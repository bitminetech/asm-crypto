import Proofs.RISCV64.Generated.SailSecp256k1PointAddDecode.Part0
import Proofs.RISCV64.Generated.SailSecp256k1PointAddDecode.Part1
import Proofs.RISCV64.Generated.SailSecp256k1PointAddDecode.Part2
import Proofs.RISCV64.Generated.SailSecp256k1PointAddDecode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSecp256k1PointAddStarts : List Nat := secp256k1pointaddDecodeStarts0 ++ (secp256k1pointaddDecodeStarts1 ++ (secp256k1pointaddDecodeStarts2 ++ (secp256k1pointaddDecodeStarts3)))

theorem secp256k1pointaddDecodeStartsComplete : some (List.range Crypto.Secp256k1.PointAddImage.RISCV64.instructions.length) = some checkedSecp256k1PointAddStarts := by
  decide +kernel

theorem secp256k1pointaddDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSecp256k1PointAddStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointAddImage.RISCV64.instructions) s off := by
  simp only [checkedSecp256k1PointAddStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact secp256k1pointaddDecodePart0 s profile off h0
  · exact secp256k1pointaddDecodePart1 s profile off h1
  · exact secp256k1pointaddDecodePart2 s profile off h2
  · exact secp256k1pointaddDecodePart3 s profile off h3

#print axioms secp256k1pointaddDecodeStartsComplete
#print axioms secp256k1pointaddDecodeAtStarts

end Crypto.RISCV64.SailPort
