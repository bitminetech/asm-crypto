import Proofs.Ed25519PublicKey.SailEd25519PointAddLeftDecode.Part0
import Proofs.Ed25519PublicKey.SailEd25519PointAddLeftDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PointAddLeftStarts : List Nat := ed25519pointaddleftDecodeStarts0 ++ (ed25519pointaddleftDecodeStarts1)

theorem ed25519pointaddleftDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.pointAddFirstImage.length) = some checkedEd25519PointAddLeftStarts := by
  decide +kernel

theorem ed25519pointaddleftDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PointAddLeftStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.pointAddFirstImage) s off := by
  simp only [checkedEd25519PointAddLeftStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact ed25519pointaddleftDecodePart0 s profile off h0
  · exact ed25519pointaddleftDecodePart1 s profile off h1

#print axioms ed25519pointaddleftDecodeStartsComplete
#print axioms ed25519pointaddleftDecodeAtStarts

end Crypto.RISCV64.SailPort
