import Proofs.RISCV64.Generated.SailBlsFastAggregateVerifyCachedDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFastAggregateVerifyCachedDecode.Part1
import Proofs.RISCV64.Generated.SailBlsFastAggregateVerifyCachedDecode.Part2
import Proofs.RISCV64.Generated.SailBlsFastAggregateVerifyCachedDecode.Part3
import Proofs.RISCV64.Generated.SailBlsFastAggregateVerifyCachedDecode.Part4
import Proofs.RISCV64.Generated.SailBlsFastAggregateVerifyCachedDecode.Part5
import Proofs.RISCV64.Generated.SailBlsFastAggregateVerifyCachedDecode.Part6
import Proofs.RISCV64.Generated.SailBlsFastAggregateVerifyCachedDecode.Part7
import Proofs.RISCV64.Generated.SailBlsFastAggregateVerifyCachedDecode.Part8

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFastAggregateVerifyCachedStarts : List Nat := blsfastaggregateverifycachedDecodeStarts0 ++ (blsfastaggregateverifycachedDecodeStarts1 ++ (blsfastaggregateverifycachedDecodeStarts2 ++ (blsfastaggregateverifycachedDecodeStarts3 ++ (blsfastaggregateverifycachedDecodeStarts4 ++ (blsfastaggregateverifycachedDecodeStarts5 ++ (blsfastaggregateverifycachedDecodeStarts6 ++ (blsfastaggregateverifycachedDecodeStarts7 ++ (blsfastaggregateverifycachedDecodeStarts8))))))))

theorem blsfastaggregateverifycachedDecodeStartsComplete : some (List.range Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions.length) = some checkedBlsFastAggregateVerifyCachedStarts := by
  decide +kernel

theorem blsfastaggregateverifycachedDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFastAggregateVerifyCachedStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFastAggregateVerifyCached.Image.riscvInstructions) s off := by
  simp only [checkedBlsFastAggregateVerifyCachedStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact blsfastaggregateverifycachedDecodePart0 s profile off h0
  · exact blsfastaggregateverifycachedDecodePart1 s profile off h1
  · exact blsfastaggregateverifycachedDecodePart2 s profile off h2
  · exact blsfastaggregateverifycachedDecodePart3 s profile off h3
  · exact blsfastaggregateverifycachedDecodePart4 s profile off h4
  · exact blsfastaggregateverifycachedDecodePart5 s profile off h5
  · exact blsfastaggregateverifycachedDecodePart6 s profile off h6
  · exact blsfastaggregateverifycachedDecodePart7 s profile off h7
  · exact blsfastaggregateverifycachedDecodePart8 s profile off h8

#print axioms blsfastaggregateverifycachedDecodeStartsComplete
#print axioms blsfastaggregateverifycachedDecodeAtStarts

end Crypto.RISCV64.SailPort
