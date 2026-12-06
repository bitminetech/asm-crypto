import Proofs.Ed25519PublicKey.SailEd25519PointMulEntryDecode.Part0
import Proofs.Ed25519PublicKey.SailEd25519PointMulEntryDecode.Part1
import Proofs.Ed25519PublicKey.SailEd25519PointMulEntryDecode.Part2
import Proofs.Ed25519PublicKey.SailEd25519PointMulEntryDecode.Part3
import Proofs.Ed25519PublicKey.SailEd25519PointMulEntryDecode.Part4

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PointMulEntryStarts : List Nat := ed25519pointmulentryDecodeStarts0 ++ (ed25519pointmulentryDecodeStarts1 ++ (ed25519pointmulentryDecodeStarts2 ++ (ed25519pointmulentryDecodeStarts3 ++ (ed25519pointmulentryDecodeStarts4))))

theorem ed25519pointmulentryDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.pointMulEntryImage.length) = some checkedEd25519PointMulEntryStarts := by
  decide +kernel

theorem ed25519pointmulentryDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PointMulEntryStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.pointMulEntryImage) s off := by
  simp only [checkedEd25519PointMulEntryStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4
  · exact ed25519pointmulentryDecodePart0 s profile off h0
  · exact ed25519pointmulentryDecodePart1 s profile off h1
  · exact ed25519pointmulentryDecodePart2 s profile off h2
  · exact ed25519pointmulentryDecodePart3 s profile off h3
  · exact ed25519pointmulentryDecodePart4 s profile off h4

#print axioms ed25519pointmulentryDecodeStartsComplete
#print axioms ed25519pointmulentryDecodeAtStarts

end Crypto.RISCV64.SailPort
