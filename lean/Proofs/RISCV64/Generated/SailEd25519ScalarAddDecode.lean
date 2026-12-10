import Proofs.RISCV64.Generated.SailEd25519ScalarAddDecode.Part0
import Proofs.RISCV64.Generated.SailEd25519ScalarAddDecode.Part1
import Proofs.RISCV64.Generated.SailEd25519ScalarAddDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519ScalarAddStarts : List Nat := ed25519scalaraddDecodeStarts0 ++ (ed25519scalaraddDecodeStarts1 ++ (ed25519scalaraddDecodeStarts2))

theorem ed25519scalaraddDecodeStartsComplete : some (List.range Crypto.Ed25519.ScalarAdd.RISCV64.instructions.length) = some checkedEd25519ScalarAddStarts := by
  decide +kernel

theorem ed25519scalaraddDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519ScalarAddStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.Ed25519.ScalarAdd.RISCV64.instructions) s off := by
  simp only [checkedEd25519ScalarAddStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact ed25519scalaraddDecodePart0 s profile off h0
  · exact ed25519scalaraddDecodePart1 s profile off h1
  · exact ed25519scalaraddDecodePart2 s profile off h2

#print axioms ed25519scalaraddDecodeStartsComplete
#print axioms ed25519scalaraddDecodeAtStarts

end Crypto.RISCV64.SailPort
