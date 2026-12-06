import Proofs.Ed25519PublicKey.SailEd25519PowerEntryDecode.Part0
import Proofs.Ed25519PublicKey.SailEd25519PowerEntryDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PowerEntryStarts : List Nat := ed25519powerentryDecodeStarts0 ++ (ed25519powerentryDecodeStarts1)

theorem ed25519powerentryDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.powerEntryImage.length) = some checkedEd25519PowerEntryStarts := by
  decide +kernel

theorem ed25519powerentryDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PowerEntryStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.powerEntryImage) s off := by
  simp only [checkedEd25519PowerEntryStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact ed25519powerentryDecodePart0 s profile off h0
  · exact ed25519powerentryDecodePart1 s profile off h1

#print axioms ed25519powerentryDecodeStartsComplete
#print axioms ed25519powerentryDecodeAtStarts

end Crypto.RISCV64.SailPort
