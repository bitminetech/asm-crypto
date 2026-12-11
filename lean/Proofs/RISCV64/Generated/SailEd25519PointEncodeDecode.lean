import Proofs.RISCV64.Generated.SailEd25519PointEncodeDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PointEncodeStarts : List Nat := ed25519pointencodeDecodeStarts0

theorem ed25519pointencodeDecodeStartsComplete : some (List.range Crypto.Ed25519.PointEncode.RISCV64.instructions.length) = some checkedEd25519PointEncodeStarts := by
  decide +kernel

theorem ed25519pointencodeDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PointEncodeStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PointEncode.RISCV64.instructions) s off := by
  exact ed25519pointencodeDecodePart0 s profile off h

#print axioms ed25519pointencodeDecodeStartsComplete
#print axioms ed25519pointencodeDecodeAtStarts

end Crypto.RISCV64.SailPort
