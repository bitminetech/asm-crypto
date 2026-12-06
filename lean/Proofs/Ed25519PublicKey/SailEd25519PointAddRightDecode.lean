import Proofs.Ed25519PublicKey.SailEd25519PointAddRightDecode.Part0
import Proofs.Ed25519PublicKey.SailEd25519PointAddRightDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PointAddRightStarts : List Nat := ed25519pointaddrightDecodeStarts0 ++ (ed25519pointaddrightDecodeStarts1)

theorem ed25519pointaddrightDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.pointAddSecondImage.length) = some checkedEd25519PointAddRightStarts := by
  decide +kernel

theorem ed25519pointaddrightDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PointAddRightStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.pointAddSecondImage) s off := by
  simp only [checkedEd25519PointAddRightStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact ed25519pointaddrightDecodePart0 s profile off h0
  · exact ed25519pointaddrightDecodePart1 s profile off h1

#print axioms ed25519pointaddrightDecodeStartsComplete
#print axioms ed25519pointaddrightDecodeAtStarts

end Crypto.RISCV64.SailPort
