import Proofs.RISCV64.Generated.SailEd25519AddDecode.Part0
import Proofs.RISCV64.Generated.SailEd25519AddDecode.Part1
import Proofs.RISCV64.Generated.SailEd25519AddDecode.Part2
import Proofs.RISCV64.Generated.SailEd25519AddDecode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519AddStarts : List Nat := ed25519addDecodeStarts0 ++ (ed25519addDecodeStarts1 ++ (ed25519addDecodeStarts2 ++ (ed25519addDecodeStarts3)))

theorem ed25519addDecodeStartsComplete : some (List.range Crypto.Ed25519.Add.RISCV64.instructions.length) = some checkedEd25519AddStarts := by
  decide +kernel

theorem ed25519addDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519AddStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Add.RISCV64.instructions) s off := by
  simp only [checkedEd25519AddStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact ed25519addDecodePart0 s profile off h0
  · exact ed25519addDecodePart1 s profile off h1
  · exact ed25519addDecodePart2 s profile off h2
  · exact ed25519addDecodePart3 s profile off h3

#print axioms ed25519addDecodeStartsComplete
#print axioms ed25519addDecodeAtStarts

end Crypto.RISCV64.SailPort
