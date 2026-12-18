import Proofs.RISCV64.Generated.SailBlsHashToG2Decode.Part0
import Proofs.RISCV64.Generated.SailBlsHashToG2Decode.Part1
import Proofs.RISCV64.Generated.SailBlsHashToG2Decode.Part2
import Proofs.RISCV64.Generated.SailBlsHashToG2Decode.Part3
import Proofs.RISCV64.Generated.SailBlsHashToG2Decode.Part4
import Proofs.RISCV64.Generated.SailBlsHashToG2Decode.Part5

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsHashToG2Starts : List Nat := blshashtog2DecodeStarts0 ++ (blshashtog2DecodeStarts1 ++ (blshashtog2DecodeStarts2 ++ (blshashtog2DecodeStarts3 ++ (blshashtog2DecodeStarts4 ++ (blshashtog2DecodeStarts5)))))

theorem blshashtog2DecodeStartsComplete : some (List.range Crypto.BlsHashToG2.riscvInstructions.length) = some checkedBlsHashToG2Starts := by
  decide +kernel

theorem blshashtog2DecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsHashToG2Starts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsHashToG2.riscvInstructions) s off := by
  simp only [checkedBlsHashToG2Starts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5
  · exact blshashtog2DecodePart0 s profile off h0
  · exact blshashtog2DecodePart1 s profile off h1
  · exact blshashtog2DecodePart2 s profile off h2
  · exact blshashtog2DecodePart3 s profile off h3
  · exact blshashtog2DecodePart4 s profile off h4
  · exact blshashtog2DecodePart5 s profile off h5

#print axioms blshashtog2DecodeStartsComplete
#print axioms blshashtog2DecodeAtStarts

end Crypto.RISCV64.SailPort
