import Proofs.RISCV64.Generated.SailBlsSecretKeyDecode.Part0
import Proofs.RISCV64.Generated.SailBlsSecretKeyDecode.Part1
import Proofs.RISCV64.Generated.SailBlsSecretKeyDecode.Part2
import Proofs.RISCV64.Generated.SailBlsSecretKeyDecode.Part3
import Proofs.RISCV64.Generated.SailBlsSecretKeyDecode.Part4

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsSecretKeyStarts : List Nat := blssecretkeyDecodeStarts0 ++ (blssecretkeyDecodeStarts1 ++ (blssecretkeyDecodeStarts2 ++ (blssecretkeyDecodeStarts3 ++ (blssecretkeyDecodeStarts4))))

theorem blssecretkeyDecodeStartsComplete : some (List.range Crypto.BlsSecretKey.RISCV64.instructions.length) = some checkedBlsSecretKeyStarts := by
  decide +kernel

theorem blssecretkeyDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsSecretKeyStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsSecretKey.RISCV64.instructions) s off := by
  simp only [checkedBlsSecretKeyStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4
  · exact blssecretkeyDecodePart0 s profile off h0
  · exact blssecretkeyDecodePart1 s profile off h1
  · exact blssecretkeyDecodePart2 s profile off h2
  · exact blssecretkeyDecodePart3 s profile off h3
  · exact blssecretkeyDecodePart4 s profile off h4

#print axioms blssecretkeyDecodeStartsComplete
#print axioms blssecretkeyDecodeAtStarts

end Crypto.RISCV64.SailPort
