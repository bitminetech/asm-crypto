import Proofs.Ed25519PublicKey.SailEd25519PublicKeyABIDecode.Part0
import Proofs.Ed25519PublicKey.SailEd25519PublicKeyABIDecode.Part1
import Proofs.Ed25519PublicKey.SailEd25519PublicKeyABIDecode.Part2

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PublicKeyABIStarts : List Nat := ed25519publickeyabiDecodeStarts0 ++ (ed25519publickeyabiDecodeStarts1 ++ (ed25519publickeyabiDecodeStarts2))

theorem ed25519publickeyabiDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions.length) = some checkedEd25519PublicKeyABIStarts := by
  decide +kernel

theorem ed25519publickeyabiDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PublicKeyABIStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.EntryImage.RISCV64.instructions) s off := by
  simp only [checkedEd25519PublicKeyABIStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact ed25519publickeyabiDecodePart0 s profile off h0
  · exact ed25519publickeyabiDecodePart1 s profile off h1
  · exact ed25519publickeyabiDecodePart2 s profile off h2

#print axioms ed25519publickeyabiDecodeStartsComplete
#print axioms ed25519publickeyabiDecodeAtStarts

end Crypto.RISCV64.SailPort
