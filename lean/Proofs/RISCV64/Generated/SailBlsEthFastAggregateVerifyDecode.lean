import Proofs.RISCV64.Generated.SailBlsEthFastAggregateVerifyDecode.Part0
import Proofs.RISCV64.Generated.SailBlsEthFastAggregateVerifyDecode.Part1
import Proofs.RISCV64.Generated.SailBlsEthFastAggregateVerifyDecode.Part2
import Proofs.RISCV64.Generated.SailBlsEthFastAggregateVerifyDecode.Part3
import Proofs.RISCV64.Generated.SailBlsEthFastAggregateVerifyDecode.Part4
import Proofs.RISCV64.Generated.SailBlsEthFastAggregateVerifyDecode.Part5

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsEthFastAggregateVerifyStarts : List Nat := blsethfastaggregateverifyDecodeStarts0 ++ (blsethfastaggregateverifyDecodeStarts1 ++ (blsethfastaggregateverifyDecodeStarts2 ++ (blsethfastaggregateverifyDecodeStarts3 ++ (blsethfastaggregateverifyDecodeStarts4 ++ (blsethfastaggregateverifyDecodeStarts5)))))

theorem blsethfastaggregateverifyDecodeStartsComplete : some (List.range Crypto.BlsEthFastAggregateVerify.Image.riscvInstructions.length) = some checkedBlsEthFastAggregateVerifyStarts := by
  decide +kernel

theorem blsethfastaggregateverifyDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsEthFastAggregateVerifyStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsEthFastAggregateVerify.Image.riscvInstructions) s off := by
  simp only [checkedBlsEthFastAggregateVerifyStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5
  · exact blsethfastaggregateverifyDecodePart0 s profile off h0
  · exact blsethfastaggregateverifyDecodePart1 s profile off h1
  · exact blsethfastaggregateverifyDecodePart2 s profile off h2
  · exact blsethfastaggregateverifyDecodePart3 s profile off h3
  · exact blsethfastaggregateverifyDecodePart4 s profile off h4
  · exact blsethfastaggregateverifyDecodePart5 s profile off h5

#print axioms blsethfastaggregateverifyDecodeStartsComplete
#print axioms blsethfastaggregateverifyDecodeAtStarts

end Crypto.RISCV64.SailPort
