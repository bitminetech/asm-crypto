import Proofs.Ed25519PublicKey.SailEd25519PublicKeySaveDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PublicKeySaveStarts : List Nat := ed25519publickeysaveDecodeStarts0

theorem ed25519publickeysaveDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.publicKeySaveImage.length) = some checkedEd25519PublicKeySaveStarts := by
  decide +kernel

theorem ed25519publickeysaveDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PublicKeySaveStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.publicKeySaveImage) s off := by
  exact ed25519publickeysaveDecodePart0 s profile off h

#print axioms ed25519publickeysaveDecodeStartsComplete
#print axioms ed25519publickeysaveDecodeAtStarts

end Crypto.RISCV64.SailPort
