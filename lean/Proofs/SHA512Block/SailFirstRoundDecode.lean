import Proofs.SHA512Block.SailFirstRoundDecode.Part0
import Proofs.SHA512Block.SailFirstRoundDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedFirstRoundStarts : List Nat := firstroundDecodeStarts0 ++ (firstroundDecodeStarts1)

theorem firstroundDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.firstRoundImage.length) = some checkedFirstRoundStarts := by
  decide +kernel

theorem firstroundDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedFirstRoundStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.firstRoundImage) s off := by
  simp only [checkedFirstRoundStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact firstroundDecodePart0 s profile off h0
  · exact firstroundDecodePart1 s profile off h1

#print axioms firstroundDecodeStartsComplete
#print axioms firstroundDecodeAtStarts

end Crypto.RISCV64.SailPort
