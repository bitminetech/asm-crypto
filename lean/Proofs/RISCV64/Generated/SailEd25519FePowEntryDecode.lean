import Proofs.RISCV64.Generated.SailEd25519FePowEntryDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519FePowEntryStarts : List Nat := ed25519fepowentryDecodeStarts0

theorem ed25519fepowentryDecodeStartsComplete : some (List.range (Crypto.Ed25519.FePow.RISCV64.instructions.take 30).length) = some checkedEd25519FePowEntryStarts := by
  decide +kernel

theorem ed25519fepowentryDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519FePowEntryStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk (Crypto.Ed25519.FePow.RISCV64.instructions.take 30)) s off := by
  exact ed25519fepowentryDecodePart0 s profile off h

#print axioms ed25519fepowentryDecodeStartsComplete
#print axioms ed25519fepowentryDecodeAtStarts

end Crypto.RISCV64.SailPort
