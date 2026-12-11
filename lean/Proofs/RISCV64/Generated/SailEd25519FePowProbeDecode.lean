import Proofs.RISCV64.Generated.SailEd25519FePowProbeDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519FePowProbeStarts : List Nat := ed25519fepowprobeDecodeStarts0

theorem ed25519fepowprobeDecodeStartsComplete : some (List.range ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 34).take 7).length) = some checkedEd25519FePowProbeStarts := by
  decide +kernel

theorem ed25519fepowprobeDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519FePowProbeStarts) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 34).take 7)) s off := by
  exact ed25519fepowprobeDecodePart0 s profile off h

#print axioms ed25519fepowprobeDecodeStartsComplete
#print axioms ed25519fepowprobeDecodeAtStarts

end Crypto.RISCV64.SailPort
