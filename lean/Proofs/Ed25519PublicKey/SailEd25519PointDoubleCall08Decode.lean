import Proofs.Ed25519PublicKey.SailEd25519PointDoubleCall08Decode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PointDoubleCall08Starts : List Nat := ed25519pointdoublecall08DecodeStarts0

theorem ed25519pointdoublecall08DecodeStartsComplete : some (List.range (Crypto.Ed25519.PublicKey.RISCV64.fieldCallImage .doubling 8).length) = some checkedEd25519PointDoubleCall08Starts := by
  decide +kernel

theorem ed25519pointdoublecall08DecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PointDoubleCall08Starts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.fieldCallImage .doubling 8)) s off := by
  exact ed25519pointdoublecall08DecodePart0 s profile off h

#print axioms ed25519pointdoublecall08DecodeStartsComplete
#print axioms ed25519pointdoublecall08DecodeAtStarts

end Crypto.RISCV64.SailPort
