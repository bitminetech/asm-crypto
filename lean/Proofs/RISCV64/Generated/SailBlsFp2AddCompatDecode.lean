import Proofs.RISCV64.Generated.SailBlsFp2AddCompatDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFp2AddCompatDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFp2AddCompatStarts : List Nat := blsfp2addcompatDecodeStarts0 ++ (blsfp2addcompatDecodeStarts1)

theorem blsfp2addcompatDecodeStartsComplete : some (List.range Crypto.BlsFp2AddCompat.riscvInstructions.length) = some checkedBlsFp2AddCompatStarts := by
  decide +kernel

theorem blsfp2addcompatDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFp2AddCompatStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsFp2AddCompat.riscvInstructions) s off := by
  simp only [checkedBlsFp2AddCompatStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact blsfp2addcompatDecodePart0 s profile off h0
  · exact blsfp2addcompatDecodePart1 s profile off h1

#print axioms blsfp2addcompatDecodeStartsComplete
#print axioms blsfp2addcompatDecodeAtStarts

end Crypto.RISCV64.SailPort
