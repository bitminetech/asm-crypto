import Proofs.RISCV64.Generated.SailBlsG1AddAffineDecode.Part0
import Proofs.RISCV64.Generated.SailBlsG1AddAffineDecode.Part1
import Proofs.RISCV64.Generated.SailBlsG1AddAffineDecode.Part2
import Proofs.RISCV64.Generated.SailBlsG1AddAffineDecode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsG1AddAffineStarts : List Nat := blsg1addaffineDecodeStarts0 ++ (blsg1addaffineDecodeStarts1 ++ (blsg1addaffineDecodeStarts2 ++ (blsg1addaffineDecodeStarts3)))

theorem blsg1addaffineDecodeStartsComplete : some (List.range Crypto.BlsG1AddAffine.riscvInstructions.length) = some checkedBlsG1AddAffineStarts := by
  decide +kernel

theorem blsg1addaffineDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsG1AddAffineStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.BlsG1AddAffine.riscvInstructions) s off := by
  simp only [checkedBlsG1AddAffineStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact blsg1addaffineDecodePart0 s profile off h0
  · exact blsg1addaffineDecodePart1 s profile off h1
  · exact blsg1addaffineDecodePart2 s profile off h2
  · exact blsg1addaffineDecodePart3 s profile off h3

#print axioms blsg1addaffineDecodeStartsComplete
#print axioms blsg1addaffineDecodeAtStarts

end Crypto.RISCV64.SailPort
