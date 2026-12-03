import Proofs.RISCV64.Generated.SailPoly1305EncryptDecode.Part0
import Proofs.RISCV64.Generated.SailPoly1305EncryptDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedPoly1305EncryptStarts : List Nat := poly1305encryptDecodeStarts0 ++ (poly1305encryptDecodeStarts1)

theorem poly1305encryptDecodeStartsComplete : some (List.range Crypto.Poly1305.RISCV64.encryptInstructions.length) = some checkedPoly1305EncryptStarts := by
  decide +kernel

theorem poly1305encryptDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedPoly1305EncryptStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Poly1305.RISCV64.encryptInstructions) s off := by
  simp only [checkedPoly1305EncryptStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact poly1305encryptDecodePart0 s profile off h0
  · exact poly1305encryptDecodePart1 s profile off h1

#print axioms poly1305encryptDecodeStartsComplete
#print axioms poly1305encryptDecodeAtStarts

end Crypto.RISCV64.SailPort
