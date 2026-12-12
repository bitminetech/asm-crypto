import Proofs.RISCV64.Generated.SailEd25519HashDecode.Part0
import Proofs.RISCV64.Generated.SailEd25519HashDecode.Part1
import Proofs.RISCV64.Generated.SailEd25519HashDecode.Part2
import Proofs.RISCV64.Generated.SailEd25519HashDecode.Part3

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519HashStarts : List Nat := ed25519hashDecodeStarts0 ++ (ed25519hashDecodeStarts1 ++ (ed25519hashDecodeStarts2 ++ (ed25519hashDecodeStarts3)))

theorem ed25519hashDecodeStartsComplete : some (List.range Crypto.Ed25519.Hash.RISCV64.unixImage.length) = some checkedEd25519HashStarts := by
  decide +kernel

theorem ed25519hashDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519HashStarts) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.Hash.RISCV64.unixImage) s off := by
  simp only [checkedEd25519HashStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact ed25519hashDecodePart0 s profile off h0
  · exact ed25519hashDecodePart1 s profile off h1
  · exact ed25519hashDecodePart2 s profile off h2
  · exact ed25519hashDecodePart3 s profile off h3

#print axioms ed25519hashDecodeStartsComplete
#print axioms ed25519hashDecodeAtStarts

end Crypto.RISCV64.SailPort
