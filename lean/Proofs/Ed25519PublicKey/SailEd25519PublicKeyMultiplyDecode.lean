import Proofs.Ed25519PublicKey.SailEd25519PublicKeyMultiplyDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PublicKeyMultiplyStarts : List Nat := ed25519publickeymultiplyDecodeStarts0

theorem ed25519publickeymultiplyDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.publicKeyMultiplyImage.length) = some checkedEd25519PublicKeyMultiplyStarts := by
  decide +kernel

theorem ed25519publickeymultiplyDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PublicKeyMultiplyStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.publicKeyMultiplyImage) s off := by
  exact ed25519publickeymultiplyDecodePart0 s profile off h

#print axioms ed25519publickeymultiplyDecodeStartsComplete
#print axioms ed25519publickeymultiplyDecodeAtStarts

end Crypto.RISCV64.SailPort
