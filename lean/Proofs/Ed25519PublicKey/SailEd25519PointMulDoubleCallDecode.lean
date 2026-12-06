import Proofs.Ed25519PublicKey.SailEd25519PointMulDoubleCallDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PointMulDoubleCallStarts : List Nat := ed25519pointmuldoublecallDecodeStarts0

theorem ed25519pointmuldoublecallDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.pointDoubleCallImage.length) = some checkedEd25519PointMulDoubleCallStarts := by
  decide +kernel

theorem ed25519pointmuldoublecallDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PointMulDoubleCallStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.pointDoubleCallImage) s off := by
  exact ed25519pointmuldoublecallDecodePart0 s profile off h

#print axioms ed25519pointmuldoublecallDecodeStartsComplete
#print axioms ed25519pointmuldoublecallDecodeAtStarts

end Crypto.RISCV64.SailPort
