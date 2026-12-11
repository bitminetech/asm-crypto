import Proofs.RISCV64.Generated.SailEd25519PointDoubleDecode.Part0
import Proofs.RISCV64.Generated.SailEd25519PointDoubleDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PointDoubleStarts : List Nat := ed25519pointdoubleDecodeStarts0 ++ (ed25519pointdoubleDecodeStarts1)

theorem ed25519pointdoubleDecodeStartsComplete : some (List.range Crypto.Ed25519.PointDouble.RISCV64.instructions.length) = some checkedEd25519PointDoubleStarts := by
  decide +kernel

theorem ed25519pointdoubleDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PointDoubleStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PointDouble.RISCV64.instructions) s off := by
  simp only [checkedEd25519PointDoubleStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact ed25519pointdoubleDecodePart0 s profile off h0
  · exact ed25519pointdoubleDecodePart1 s profile off h1

#print axioms ed25519pointdoubleDecodeStartsComplete
#print axioms ed25519pointdoubleDecodeAtStarts

end Crypto.RISCV64.SailPort
