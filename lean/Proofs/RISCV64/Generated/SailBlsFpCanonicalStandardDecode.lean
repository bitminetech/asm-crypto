import Proofs.RISCV64.Generated.SailBlsFpCanonicalStandardDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFpCanonicalStandardDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFpCanonicalStandardStarts : List Nat := blsfpcanonicalstandardDecodeStarts0 ++ (blsfpcanonicalstandardDecodeStarts1)

theorem blsfpcanonicalstandardDecodeStartsComplete : some (List.range Crypto.BlsFpCanonical.Standard.riscvInstructions.length) = some checkedBlsFpCanonicalStandardStarts := by
  decide +kernel

theorem blsfpcanonicalstandardDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFpCanonicalStandardStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpCanonical.Standard.riscvInstructions) s off := by
  simp only [checkedBlsFpCanonicalStandardStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact blsfpcanonicalstandardDecodePart0 s profile off h0
  · exact blsfpcanonicalstandardDecodePart1 s profile off h1

#print axioms blsfpcanonicalstandardDecodeStartsComplete
#print axioms blsfpcanonicalstandardDecodeAtStarts

end Crypto.RISCV64.SailPort
