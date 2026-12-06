import Proofs.Ed25519PublicKey.SailEd25519PointMulAddCallDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PointMulAddCallStarts : List Nat := ed25519pointmuladdcallDecodeStarts0

theorem ed25519pointmuladdcallDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.pointAddCallImage.length) = some checkedEd25519PointMulAddCallStarts := by
  decide +kernel

theorem ed25519pointmuladdcallDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PointMulAddCallStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.pointAddCallImage) s off := by
  exact ed25519pointmuladdcallDecodePart0 s profile off h

#print axioms ed25519pointmuladdcallDecodeStartsComplete
#print axioms ed25519pointmuladdcallDecodeAtStarts

end Crypto.RISCV64.SailPort
