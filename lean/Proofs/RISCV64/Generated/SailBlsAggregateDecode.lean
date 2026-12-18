import Proofs.RISCV64.Generated.SailBlsAggregateDecode.Part0
import Proofs.RISCV64.Generated.SailBlsAggregateDecode.Part1
import Proofs.RISCV64.Generated.SailBlsAggregateDecode.Part2
import Proofs.RISCV64.Generated.SailBlsAggregateDecode.Part3
import Proofs.RISCV64.Generated.SailBlsAggregateDecode.Part4

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsAggregateStarts : List Nat := blsaggregateDecodeStarts0 ++ (blsaggregateDecodeStarts1 ++ (blsaggregateDecodeStarts2 ++ (blsaggregateDecodeStarts3 ++ (blsaggregateDecodeStarts4))))

theorem blsaggregateDecodeStartsComplete : some (List.range Crypto.BlsAggregate.Image.riscvInstructions.length) = some checkedBlsAggregateStarts := by
  decide +kernel

theorem blsaggregateDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsAggregateStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsAggregate.Image.riscvInstructions) s off := by
  simp only [checkedBlsAggregateStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4
  · exact blsaggregateDecodePart0 s profile off h0
  · exact blsaggregateDecodePart1 s profile off h1
  · exact blsaggregateDecodePart2 s profile off h2
  · exact blsaggregateDecodePart3 s profile off h3
  · exact blsaggregateDecodePart4 s profile off h4

#print axioms blsaggregateDecodeStartsComplete
#print axioms blsaggregateDecodeAtStarts

end Crypto.RISCV64.SailPort
