import Proofs.RISCV64.Generated.SailEd25519FePowLatchDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519FePowLatchStarts : List Nat := ed25519fepowlatchDecodeStarts0

theorem ed25519fepowlatchDecodeStartsComplete : some (List.range ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 54).take 2).length) = some checkedEd25519FePowLatchStarts := by
  decide +kernel

theorem ed25519fepowlatchDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519FePowLatchStarts) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 54).take 2)) s off := by
  exact ed25519fepowlatchDecodePart0 s profile off h

#print axioms ed25519fepowlatchDecodeStartsComplete
#print axioms ed25519fepowlatchDecodeAtStarts

end Crypto.RISCV64.SailPort
