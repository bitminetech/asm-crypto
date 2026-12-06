import Proofs.Ed25519PublicKey.SailEd25519PointDoubleReturnDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PointDoubleReturnStarts : List Nat := ed25519pointdoublereturnDecodeStarts0

theorem ed25519pointdoublereturnDecodeStartsComplete : some (List.range (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling).length) = some checkedEd25519PointDoubleReturnStarts := by
  decide +kernel

theorem ed25519pointdoublereturnDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PointDoubleReturnStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.PointOperation.returnImage .doubling)) s off := by
  exact ed25519pointdoublereturnDecodePart0 s profile off h

#print axioms ed25519pointdoublereturnDecodeStartsComplete
#print axioms ed25519pointdoublereturnDecodeAtStarts

end Crypto.RISCV64.SailPort
