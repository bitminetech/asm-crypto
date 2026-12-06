import Proofs.Ed25519PublicKey.SailEd25519PointAddCall16Decode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PointAddCall16Starts : List Nat := ed25519pointaddcall16DecodeStarts0

theorem ed25519pointaddcall16DecodeStartsComplete : some (List.range (Crypto.Ed25519.PublicKey.RISCV64.fieldCallImage .addition 16).length) = some checkedEd25519PointAddCall16Starts := by
  decide +kernel

theorem ed25519pointaddcall16DecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PointAddCall16Starts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.fieldCallImage .addition 16)) s off := by
  exact ed25519pointaddcall16DecodePart0 s profile off h

#print axioms ed25519pointaddcall16DecodeStartsComplete
#print axioms ed25519pointaddcall16DecodeAtStarts

end Crypto.RISCV64.SailPort
