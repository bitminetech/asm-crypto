import Proofs.Ed25519PublicKey.SailEd25519PointAddCall04Decode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PointAddCall04Starts : List Nat := ed25519pointaddcall04DecodeStarts0

theorem ed25519pointaddcall04DecodeStartsComplete : some (List.range (Crypto.Ed25519.PublicKey.RISCV64.fieldCallImage .addition 4).length) = some checkedEd25519PointAddCall04Starts := by
  decide +kernel

theorem ed25519pointaddcall04DecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PointAddCall04Starts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.PublicKey.RISCV64.fieldCallImage .addition 4)) s off := by
  exact ed25519pointaddcall04DecodePart0 s profile off h

#print axioms ed25519pointaddcall04DecodeStartsComplete
#print axioms ed25519pointaddcall04DecodeAtStarts

end Crypto.RISCV64.SailPort
