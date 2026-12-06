import Proofs.Ed25519PublicKey.SailEd25519PointMulOutputDecode.Part0
import Proofs.Ed25519PublicKey.SailEd25519PointMulOutputDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PointMulOutputStarts : List Nat := ed25519pointmuloutputDecodeStarts0 ++ (ed25519pointmuloutputDecodeStarts1)

theorem ed25519pointmuloutputDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.pointOutputImage.length) = some checkedEd25519PointMulOutputStarts := by
  decide +kernel

theorem ed25519pointmuloutputDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PointMulOutputStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.pointOutputImage) s off := by
  simp only [checkedEd25519PointMulOutputStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact ed25519pointmuloutputDecodePart0 s profile off h0
  · exact ed25519pointmuloutputDecodePart1 s profile off h1

#print axioms ed25519pointmuloutputDecodeStartsComplete
#print axioms ed25519pointmuloutputDecodeAtStarts

end Crypto.RISCV64.SailPort
