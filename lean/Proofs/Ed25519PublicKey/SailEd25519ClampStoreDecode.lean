import Proofs.Ed25519PublicKey.SailEd25519ClampStoreDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519ClampStoreStarts : List Nat := ed25519clampstoreDecodeStarts0

theorem ed25519clampstoreDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.clampStoreImage.length) = some checkedEd25519ClampStoreStarts := by
  decide +kernel

theorem ed25519clampstoreDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519ClampStoreStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.clampStoreImage) s off := by
  exact ed25519clampstoreDecodePart0 s profile off h

#print axioms ed25519clampstoreDecodeStartsComplete
#print axioms ed25519clampstoreDecodeAtStarts

end Crypto.RISCV64.SailPort
