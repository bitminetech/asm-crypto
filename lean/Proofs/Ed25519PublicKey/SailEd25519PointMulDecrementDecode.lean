import Proofs.Ed25519PublicKey.SailEd25519PointMulDecrementDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PointMulDecrementStarts : List Nat := ed25519pointmuldecrementDecodeStarts0

theorem ed25519pointmuldecrementDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.scalarDecrementImage.length) = some checkedEd25519PointMulDecrementStarts := by
  decide +kernel

theorem ed25519pointmuldecrementDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PointMulDecrementStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.scalarDecrementImage) s off := by
  exact ed25519pointmuldecrementDecodePart0 s profile off h

#print axioms ed25519pointmuldecrementDecodeStartsComplete
#print axioms ed25519pointmuldecrementDecodeAtStarts

end Crypto.RISCV64.SailPort
