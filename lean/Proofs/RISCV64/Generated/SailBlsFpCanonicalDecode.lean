import Proofs.RISCV64.Generated.SailBlsFpCanonicalDecode.Part0
import Proofs.RISCV64.Generated.SailBlsFpCanonicalDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedBlsFpCanonicalStarts : List Nat := blsfpcanonicalDecodeStarts0 ++ (blsfpcanonicalDecodeStarts1)

theorem blsfpcanonicalDecodeStartsComplete : some (List.range Crypto.BlsFpCanonical.riscvInstructions.length) = some checkedBlsFpCanonicalStarts := by
  decide +kernel

theorem blsfpcanonicalDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedBlsFpCanonicalStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.BlsFpCanonical.riscvInstructions) s off := by
  simp only [checkedBlsFpCanonicalStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact blsfpcanonicalDecodePart0 s profile off h0
  · exact blsfpcanonicalDecodePart1 s profile off h1

#print axioms blsfpcanonicalDecodeStartsComplete
#print axioms blsfpcanonicalDecodeAtStarts

end Crypto.RISCV64.SailPort
