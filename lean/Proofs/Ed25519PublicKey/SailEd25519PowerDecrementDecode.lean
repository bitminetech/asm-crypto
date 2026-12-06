import Proofs.Ed25519PublicKey.SailEd25519PowerDecrementDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PowerDecrementStarts : List Nat := ed25519powerdecrementDecodeStarts0

theorem ed25519powerdecrementDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.powerDecrementImage.length) = some checkedEd25519PowerDecrementStarts := by
  decide +kernel

theorem ed25519powerdecrementDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PowerDecrementStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.powerDecrementImage) s off := by
  exact ed25519powerdecrementDecodePart0 s profile off h

#print axioms ed25519powerdecrementDecodeStartsComplete
#print axioms ed25519powerdecrementDecodeAtStarts

end Crypto.RISCV64.SailPort
