import Proofs.RISCV64.Generated.SailPoly1305InitDecode.Part0
import Proofs.RISCV64.Generated.SailPoly1305InitDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedPoly1305InitStarts : List Nat := poly1305initDecodeStarts0 ++ (poly1305initDecodeStarts1)

theorem poly1305initDecodeStartsComplete : some (List.range Crypto.Poly1305.RISCV64.initInstructions.length) = some checkedPoly1305InitStarts := by
  decide +kernel

theorem poly1305initDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedPoly1305InitStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Poly1305.RISCV64.initInstructions) s off := by
  simp only [checkedPoly1305InitStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact poly1305initDecodePart0 s profile off h0
  · exact poly1305initDecodePart1 s profile off h1

#print axioms poly1305initDecodeStartsComplete
#print axioms poly1305initDecodeAtStarts

end Crypto.RISCV64.SailPort
