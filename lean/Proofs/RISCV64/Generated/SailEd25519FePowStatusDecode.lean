import Proofs.RISCV64.Generated.SailEd25519FePowStatusDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519FePowStatusStarts : List Nat := ed25519fepowstatusDecodeStarts0

theorem ed25519fepowstatusDecodeStartsComplete : some (List.range ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 55).take 1).length) = some checkedEd25519FePowStatusStarts := by
  decide +kernel

theorem ed25519fepowstatusDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519FePowStatusStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk ((Crypto.Ed25519.FePow.RISCV64.instructions.drop 55).take 1)) s off := by
  exact ed25519fepowstatusDecodePart0 s profile off h

#print axioms ed25519fepowstatusDecodeStartsComplete
#print axioms ed25519fepowstatusDecodeAtStarts

end Crypto.RISCV64.SailPort
