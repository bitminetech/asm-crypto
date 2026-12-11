import Proofs.RISCV64.Generated.SailEd25519PointAddDecode.Part0
import Proofs.RISCV64.Generated.SailEd25519PointAddDecode.Part1
import Proofs.RISCV64.Generated.SailEd25519PointAddDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PointAddStarts : List Nat := ed25519pointaddDecodeStarts0 ++ (ed25519pointaddDecodeStarts1 ++ (ed25519pointaddDecodeStarts2))

theorem ed25519pointaddDecodeStartsComplete : some (List.range Crypto.Ed25519.PointAdd.RISCV64.instructions.length) = some checkedEd25519PointAddStarts := by
  decide +kernel

theorem ed25519pointaddDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PointAddStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PointAdd.RISCV64.instructions) s off := by
  simp only [checkedEd25519PointAddStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact ed25519pointaddDecodePart0 s profile off h0
  · exact ed25519pointaddDecodePart1 s profile off h1
  · exact ed25519pointaddDecodePart2 s profile off h2

#print axioms ed25519pointaddDecodeStartsComplete
#print axioms ed25519pointaddDecodeAtStarts

end Crypto.RISCV64.SailPort
