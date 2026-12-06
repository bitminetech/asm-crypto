import Proofs.Ed25519PublicKey.SailEd25519PowerSquareCallDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PowerSquareCallStarts : List Nat := ed25519powersquarecallDecodeStarts0

theorem ed25519powersquarecallDecodeStartsComplete : some (List.range Crypto.Ed25519.PublicKey.RISCV64.powerSquareCallImage.length) = some checkedEd25519PowerSquareCallStarts := by
  decide +kernel

theorem ed25519powersquarecallDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PowerSquareCallStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Ed25519.PublicKey.RISCV64.powerSquareCallImage) s off := by
  exact ed25519powersquarecallDecodePart0 s profile off h

#print axioms ed25519powersquarecallDecodeStartsComplete
#print axioms ed25519powersquarecallDecodeAtStarts

end Crypto.RISCV64.SailPort
