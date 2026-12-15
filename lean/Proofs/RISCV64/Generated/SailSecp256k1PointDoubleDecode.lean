import Proofs.RISCV64.Generated.SailSecp256k1PointDoubleDecode.Part0
import Proofs.RISCV64.Generated.SailSecp256k1PointDoubleDecode.Part1
import Proofs.RISCV64.Generated.SailSecp256k1PointDoubleDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSecp256k1PointDoubleStarts : List Nat := secp256k1pointdoubleDecodeStarts0 ++ (secp256k1pointdoubleDecodeStarts1 ++ (secp256k1pointdoubleDecodeStarts2))

theorem secp256k1pointdoubleDecodeStartsComplete : some (List.range Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions.length) = some checkedSecp256k1PointDoubleStarts := by
  decide +kernel

theorem secp256k1pointdoubleDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSecp256k1PointDoubleStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.PointDoubleImage.RISCV64.instructions) s off := by
  simp only [checkedSecp256k1PointDoubleStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact secp256k1pointdoubleDecodePart0 s profile off h0
  · exact secp256k1pointdoubleDecodePart1 s profile off h1
  · exact secp256k1pointdoubleDecodePart2 s profile off h2

#print axioms secp256k1pointdoubleDecodeStartsComplete
#print axioms secp256k1pointdoubleDecodeAtStarts

end Crypto.RISCV64.SailPort
