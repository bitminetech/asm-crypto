import Proofs.RISCV64.Generated.SailEd25519FePowProductCallDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519FePowProductCallStarts : List Nat := ed25519fepowproductcallDecodeStarts0

theorem ed25519fepowproductcallDecodeStartsComplete : some (List.range ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 41).take 4).length) = some checkedEd25519FePowProductCallStarts := by
  decide +kernel

theorem ed25519fepowproductcallDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519FePowProductCallStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 41).take 4)) s off := by
  exact ed25519fepowproductcallDecodePart0 s profile off h

#print axioms ed25519fepowproductcallDecodeStartsComplete
#print axioms ed25519fepowproductcallDecodeAtStarts

end Crypto.RISCV64.SailPort
