import Proofs.RISCV64.Generated.SailPoly1305DecryptDecode.Part0
import Proofs.RISCV64.Generated.SailPoly1305DecryptDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedPoly1305DecryptStarts : List Nat := poly1305decryptDecodeStarts0 ++ (poly1305decryptDecodeStarts1)

theorem poly1305decryptDecodeStartsComplete : some (List.range Crypto.Poly1305.RISCV64.decryptInstructions.length) = some checkedPoly1305DecryptStarts := by
  decide +kernel

theorem poly1305decryptDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedPoly1305DecryptStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Poly1305.RISCV64.decryptInstructions) s off := by
  simp only [checkedPoly1305DecryptStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact poly1305decryptDecodePart0 s profile off h0
  · exact poly1305decryptDecodePart1 s profile off h1

#print axioms poly1305decryptDecodeStartsComplete
#print axioms poly1305decryptDecodeAtStarts

end Crypto.RISCV64.SailPort
