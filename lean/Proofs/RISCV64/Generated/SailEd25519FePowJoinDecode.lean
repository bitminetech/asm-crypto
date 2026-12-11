import Proofs.RISCV64.Generated.SailEd25519FePowJoinDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519FePowJoinStarts : List Nat := ed25519fepowjoinDecodeStarts0

theorem ed25519fepowjoinDecodeStartsComplete : some (List.range ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 45).take 1).length) = some checkedEd25519FePowJoinStarts := by
  decide +kernel

theorem ed25519fepowjoinDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519FePowJoinStarts) : (ChunkImageDecodeAt Crypto.Ed25519.FePow.RISCV64.joinInstruction Crypto.Ed25519.FePow.RISCV64.decodeJoin ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 45).take 1)) s off := by
  exact ed25519fepowjoinDecodePart0 s profile off h

#print axioms ed25519fepowjoinDecodeStartsComplete
#print axioms ed25519fepowjoinDecodeAtStarts

end Crypto.RISCV64.SailPort
