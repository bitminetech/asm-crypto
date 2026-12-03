import Proofs.RISCV64.Generated.SailChaCha20XorDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedChaCha20XorStarts : List Nat := chacha20xorDecodeStarts0

theorem chacha20xorDecodeStartsComplete : some (List.range Crypto.ChaCha20.RISCV64.xorInstructions.length) = some checkedChaCha20XorStarts := by
  decide +kernel

theorem chacha20xorDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedChaCha20XorStarts) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.xorInstructions) s off := by
  exact chacha20xorDecodePart0 s profile off h

#print axioms chacha20xorDecodeStartsComplete
#print axioms chacha20xorDecodeAtStarts

end Crypto.RISCV64.SailPort
