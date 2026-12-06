import Proofs.Ed25519PublicKey.SailEd25519PointDoubleCall05Decode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PointDoubleCall05Starts : List Nat := ed25519pointdoublecall05DecodeStarts0

theorem ed25519pointdoublecall05DecodeStartsComplete : some (List.range (Crypto.Ed25519.PublicKey.RISCV64.fieldCallImage .doubling 5).length) = some checkedEd25519PointDoubleCall05Starts := by
  decide +kernel

theorem ed25519pointdoublecall05DecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PointDoubleCall05Starts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.fieldCallImage .doubling 5)) s off := by
  exact ed25519pointdoublecall05DecodePart0 s profile off h

#print axioms ed25519pointdoublecall05DecodeStartsComplete
#print axioms ed25519pointdoublecall05DecodeAtStarts

end Crypto.RISCV64.SailPort
