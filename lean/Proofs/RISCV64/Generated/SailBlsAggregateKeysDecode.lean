import Proofs.RISCV64.Generated.SailBlsAggregateKeysDecode.Part0
import Proofs.RISCV64.Generated.SailBlsAggregateKeysDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsAggregateKeysStarts : List Nat := blsaggregatekeysDecodeStarts0 ++ (blsaggregatekeysDecodeStarts1)

theorem blsaggregatekeysDecodeStartsComplete : some (List.range Crypto.BlsAggregateKeys.Image.riscvInstructions.length) = some checkedBlsAggregateKeysStarts := by
  decide +kernel

theorem blsaggregatekeysDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsAggregateKeysStarts) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.callerInstruction Crypto.P256.PointMul.RISCV64.decodeChunk Crypto.BlsAggregateKeys.Image.riscvInstructions) s off := by
  simp only [checkedBlsAggregateKeysStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact blsaggregatekeysDecodePart0 s profile off h0
  · exact blsaggregatekeysDecodePart1 s profile off h1

#print axioms blsaggregatekeysDecodeStartsComplete
#print axioms blsaggregatekeysDecodeAtStarts

end Crypto.RISCV64.SailPort
