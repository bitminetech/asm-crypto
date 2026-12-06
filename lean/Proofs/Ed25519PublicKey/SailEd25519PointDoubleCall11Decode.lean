import Proofs.Ed25519PublicKey.SailEd25519PointDoubleCall11Decode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PointDoubleCall11Starts : List Nat := ed25519pointdoublecall11DecodeStarts0

theorem ed25519pointdoublecall11DecodeStartsComplete : some (List.range (Crypto.Ed25519.PublicKey.RISCV64.fieldCallImage .doubling 11).length) = some checkedEd25519PointDoubleCall11Starts := by
  decide +kernel

theorem ed25519pointdoublecall11DecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PointDoubleCall11Starts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.fieldCallImage .doubling 11)) s off := by
  exact ed25519pointdoublecall11DecodePart0 s profile off h

#print axioms ed25519pointdoublecall11DecodeStartsComplete
#print axioms ed25519pointdoublecall11DecodeAtStarts

end Crypto.RISCV64.SailPort
