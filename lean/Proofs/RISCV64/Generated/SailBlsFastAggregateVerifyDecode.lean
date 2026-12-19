import Proofs.RISCV64.Generated.SailBlsFastAggregateVerifyDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFastAggregateVerifyDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFastAggregateVerifyDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFastAggregateVerifyStarts : List Nat := blsfastaggregateverifyDecodeStarts0 ++ (blsfastaggregateverifyDecodeStarts1 ++ (blsfastaggregateverifyDecodeStarts2))

theorem blsfastaggregateverifyDecodeStartsComplete : some (List.range Crypto.BlsFastAggregateVerify.Image.riscvInstructions.length) = some checkedBlsFastAggregateVerifyStarts := by
  decide +kernel

theorem blsfastaggregateverifyDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFastAggregateVerifyStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerify.Image.riscvInstructions) s off := by
  simp only [checkedBlsFastAggregateVerifyStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact blsfastaggregateverifyDecodePart0 s profile off h0
  · exact blsfastaggregateverifyDecodePart1 s profile off h1
  · exact blsfastaggregateverifyDecodePart2 s profile off h2

#print axioms blsfastaggregateverifyDecodeStartsComplete
#print axioms blsfastaggregateverifyDecodeAtStarts

end Crypto.RISCV64.SailPort
