import Proofs.Ed25519PublicKey.SailEd25519PointAddCall12Decode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PointAddCall12Starts : List Nat := ed25519pointaddcall12DecodeStarts0

theorem ed25519pointaddcall12DecodeStartsComplete : some (List.range (Crypto.Ed25519.PublicKey.RISCV64.fieldCallImage .addition 12).length) = some checkedEd25519PointAddCall12Starts := by
  decide +kernel

theorem ed25519pointaddcall12DecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PointAddCall12Starts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.fieldCallImage .addition 12)) s off := by
  exact ed25519pointaddcall12DecodePart0 s profile off h

#print axioms ed25519pointaddcall12DecodeStartsComplete
#print axioms ed25519pointaddcall12DecodeAtStarts

end Crypto.RISCV64.SailPort
