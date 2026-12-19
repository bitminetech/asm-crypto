import Proofs.RISCV64.Generated.SailBlsSignDecode.Part0
import Proofs.RISCV64.Generated.SailBlsSignDecode.Part1
import Proofs.RISCV64.Generated.SailBlsSignDecode.Part2
import Proofs.RISCV64.Generated.SailBlsSignDecode.Part3
import Proofs.RISCV64.Generated.SailBlsSignDecode.Part4

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsSignStarts : List Nat := blssignDecodeStarts0 ++ (blssignDecodeStarts1 ++ (blssignDecodeStarts2 ++ (blssignDecodeStarts3 ++ (blssignDecodeStarts4))))

theorem blssignDecodeStartsComplete : some (List.range Crypto.BlsSign.riscvInstructions.length) = some checkedBlsSignStarts := by
  decide +kernel

theorem blssignDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsSignStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsSign.riscvInstructions) s off := by
  simp only [checkedBlsSignStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4
  · exact blssignDecodePart0 s profile off h0
  · exact blssignDecodePart1 s profile off h1
  · exact blssignDecodePart2 s profile off h2
  · exact blssignDecodePart3 s profile off h3
  · exact blssignDecodePart4 s profile off h4

#print axioms blssignDecodeStartsComplete
#print axioms blssignDecodeAtStarts

end Crypto.RISCV64.SailPort
