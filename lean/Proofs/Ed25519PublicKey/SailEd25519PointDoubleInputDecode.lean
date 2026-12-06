import Proofs.Ed25519PublicKey.SailEd25519PointDoubleInputDecode.Part0
import Proofs.Ed25519PublicKey.SailEd25519PointDoubleInputDecode.Part1

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PointDoubleInputStarts : List Nat := ed25519pointdoubleinputDecodeStarts0 ++ (ed25519pointdoubleinputDecodeStarts1)

theorem ed25519pointdoubleinputDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.pointDoubleImage.length) = some checkedEd25519PointDoubleInputStarts := by
  decide +kernel

theorem ed25519pointdoubleinputDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PointDoubleInputStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.pointDoubleImage) s off := by
  simp only [checkedEd25519PointDoubleInputStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact ed25519pointdoubleinputDecodePart0 s profile off h0
  · exact ed25519pointdoubleinputDecodePart1 s profile off h1

#print axioms ed25519pointdoubleinputDecodeStartsComplete
#print axioms ed25519pointdoubleinputDecodeAtStarts

end Crypto.RISCV64.SailPort
