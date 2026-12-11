import Proofs.RISCV64.Generated.SailEd25519FePowSquareCopyDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519FePowSquareCopyStarts : List Nat := ed25519fepowsquarecopyDecodeStarts0

theorem ed25519fepowsquarecopyDecodeStartsComplete : some (List.range ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 46).take 8).length) = some checkedEd25519FePowSquareCopyStarts := by
  decide +kernel

theorem ed25519fepowsquarecopyDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519FePowSquareCopyStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 46).take 8)) s off := by
  exact ed25519fepowsquarecopyDecodePart0 s profile off h

#print axioms ed25519fepowsquarecopyDecodeStartsComplete
#print axioms ed25519fepowsquarecopyDecodeAtStarts

end Crypto.RISCV64.SailPort
