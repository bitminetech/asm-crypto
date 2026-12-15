import Proofs.RISCV64.Generated.SailSecp256k1LiftXDecode.Part0
import Proofs.RISCV64.Generated.SailSecp256k1LiftXDecode.Part1
import Proofs.RISCV64.Generated.SailSecp256k1LiftXDecode.Part2
import Proofs.RISCV64.Generated.SailSecp256k1LiftXDecode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSecp256k1LiftXStarts : List Nat := secp256k1liftxDecodeStarts0 ++ (secp256k1liftxDecodeStarts1 ++ (secp256k1liftxDecodeStarts2 ++ (secp256k1liftxDecodeStarts3)))

theorem secp256k1liftxDecodeStartsComplete : some (List.range Crypto.Secp256k1.LiftXImage.RISCV64.instructions.length) = some checkedSecp256k1LiftXStarts := by
  decide +kernel

theorem secp256k1liftxDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSecp256k1LiftXStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions) s off := by
  simp only [checkedSecp256k1LiftXStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact secp256k1liftxDecodePart0 s profile off h0
  · exact secp256k1liftxDecodePart1 s profile off h1
  · exact secp256k1liftxDecodePart2 s profile off h2
  · exact secp256k1liftxDecodePart3 s profile off h3

#print axioms secp256k1liftxDecodeStartsComplete
#print axioms secp256k1liftxDecodeAtStarts

end Crypto.RISCV64.SailPort
