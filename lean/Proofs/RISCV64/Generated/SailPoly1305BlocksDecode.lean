import Proofs.RISCV64.Generated.SailPoly1305BlocksDecode.Part0
import Proofs.RISCV64.Generated.SailPoly1305BlocksDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedPoly1305BlocksStarts : List Nat := poly1305blocksDecodeStarts0 ++ (poly1305blocksDecodeStarts1)

theorem poly1305blocksDecodeStartsComplete : some (List.range Crypto.Poly1305.RISCV64.blocksInstructions.length) = some checkedPoly1305BlocksStarts := by
  decide +kernel

theorem poly1305blocksDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedPoly1305BlocksStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Poly1305.RISCV64.blocksInstructions) s off := by
  simp only [checkedPoly1305BlocksStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact poly1305blocksDecodePart0 s profile off h0
  · exact poly1305blocksDecodePart1 s profile off h1

#print axioms poly1305blocksDecodeStartsComplete
#print axioms poly1305blocksDecodeAtStarts

end Crypto.RISCV64.SailPort
