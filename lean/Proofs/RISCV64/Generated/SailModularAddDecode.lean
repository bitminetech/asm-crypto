import Proofs.RISCV64.Generated.SailModularAddDecode.Part0
import Proofs.RISCV64.Generated.SailModularAddDecode.Part1
import Proofs.RISCV64.Generated.SailModularAddDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedP256ModAddStarts : List Nat := p256modaddDecodeStarts0 ++ (p256modaddDecodeStarts1 ++ (p256modaddDecodeStarts2))

theorem p256modaddDecodeStartsComplete : some (List.range Crypto.P256.ModAdd.RISCV64.instructions.length) = some checkedP256ModAddStarts := by
  decide +kernel

theorem p256modaddDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedP256ModAddStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.P256.ModAdd.RISCV64.instructions) s off := by
  simp only [checkedP256ModAddStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact p256modaddDecodePart0 s profile off h0
  · exact p256modaddDecodePart1 s profile off h1
  · exact p256modaddDecodePart2 s profile off h2


end Crypto.RISCV64.SailPort
