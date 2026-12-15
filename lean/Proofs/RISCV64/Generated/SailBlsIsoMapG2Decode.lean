import Proofs.RISCV64.Generated.SailBlsIsoMapG2Decode.Part0
import Proofs.RISCV64.Generated.SailBlsIsoMapG2Decode.Part1
import Proofs.RISCV64.Generated.SailBlsIsoMapG2Decode.Part2
import Proofs.RISCV64.Generated.SailBlsIsoMapG2Decode.Part3
import Proofs.RISCV64.Generated.SailBlsIsoMapG2Decode.Part4
import Proofs.RISCV64.Generated.SailBlsIsoMapG2Decode.Part5
import Proofs.RISCV64.Generated.SailBlsIsoMapG2Decode.Part6
import Proofs.RISCV64.Generated.SailBlsIsoMapG2Decode.Part7
import Proofs.RISCV64.Generated.SailBlsIsoMapG2Decode.Part8
import Proofs.RISCV64.Generated.SailBlsIsoMapG2Decode.Part9

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsIsoMapG2Starts : List Nat := blsisomapg2DecodeStarts0 ++ (blsisomapg2DecodeStarts1 ++ (blsisomapg2DecodeStarts2 ++ (blsisomapg2DecodeStarts3 ++ (blsisomapg2DecodeStarts4 ++ (blsisomapg2DecodeStarts5 ++ (blsisomapg2DecodeStarts6 ++ (blsisomapg2DecodeStarts7 ++ (blsisomapg2DecodeStarts8 ++ (blsisomapg2DecodeStarts9)))))))))

theorem blsisomapg2DecodeStartsComplete : some (List.range Crypto.BlsIsoMapG2.riscvInstructions.length) = some checkedBlsIsoMapG2Starts := by
  decide +kernel

theorem blsisomapg2DecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsIsoMapG2Starts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsIsoMapG2.riscvInstructions) s off := by
  simp only [checkedBlsIsoMapG2Starts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · exact blsisomapg2DecodePart0 s profile off h0
  · exact blsisomapg2DecodePart1 s profile off h1
  · exact blsisomapg2DecodePart2 s profile off h2
  · exact blsisomapg2DecodePart3 s profile off h3
  · exact blsisomapg2DecodePart4 s profile off h4
  · exact blsisomapg2DecodePart5 s profile off h5
  · exact blsisomapg2DecodePart6 s profile off h6
  · exact blsisomapg2DecodePart7 s profile off h7
  · exact blsisomapg2DecodePart8 s profile off h8
  · exact blsisomapg2DecodePart9 s profile off h9

#print axioms blsisomapg2DecodeStartsComplete
#print axioms blsisomapg2DecodeAtStarts

end Crypto.RISCV64.SailPort
