import Proofs.RISCV64.Generated.SailEd25519FePowSquareCallDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519FePowSquareCallStarts : List Nat := ed25519fepowsquarecallDecodeStarts0

theorem ed25519fepowsquarecallDecodeStartsComplete : some (List.range ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 30).take 4).length) = some checkedEd25519FePowSquareCallStarts := by
  decide +kernel

theorem ed25519fepowsquarecallDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519FePowSquareCallStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 30).take 4)) s off := by
  exact ed25519fepowsquarecallDecodePart0 s profile off h

#print axioms ed25519fepowsquarecallDecodeStartsComplete
#print axioms ed25519fepowsquarecallDecodeAtStarts

end Crypto.RISCV64.SailPort
