import Proofs.Ed25519Sign.Generated.SailEd25519SignEntryDecode.Part0
import Proofs.Ed25519Sign.Generated.SailEd25519SignEntryDecode.Part1
import Proofs.Ed25519Sign.Generated.SailEd25519SignEntryDecode.Part2
import Proofs.Ed25519Sign.Generated.SailEd25519SignEntryDecode.Part3
import Proofs.Ed25519Sign.Generated.SailEd25519SignEntryDecode.Part4
import Proofs.Ed25519Sign.Generated.SailEd25519SignEntryDecode.Part5

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519SignEntryStarts : List Nat := ed25519signentryDecodeStarts0 ++ (ed25519signentryDecodeStarts1 ++ (ed25519signentryDecodeStarts2 ++ (ed25519signentryDecodeStarts3 ++ (ed25519signentryDecodeStarts4 ++ (ed25519signentryDecodeStarts5)))))

theorem ed25519signentryDecodeStartsComplete : some (List.range Crypto.Ed25519.Sign.RISCV64.image.length) = some checkedEd25519SignEntryStarts := by
  decide +kernel

theorem ed25519signentryDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519SignEntryStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.Sign.RISCV64.image) s off := by
  simp only [checkedEd25519SignEntryStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5
  · exact ed25519signentryDecodePart0 s profile off h0
  · exact ed25519signentryDecodePart1 s profile off h1
  · exact ed25519signentryDecodePart2 s profile off h2
  · exact ed25519signentryDecodePart3 s profile off h3
  · exact ed25519signentryDecodePart4 s profile off h4
  · exact ed25519signentryDecodePart5 s profile off h5

#print axioms ed25519signentryDecodeStartsComplete
#print axioms ed25519signentryDecodeAtStarts

end Crypto.RISCV64.SailPort
