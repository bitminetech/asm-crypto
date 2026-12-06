import Proofs.SHA512Block.SailSHA512SeedLengthWriteBodyDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512SeedLengthWriteBodyStarts : List Nat := sha512seedlengthwritebodyDecodeStarts0

theorem sha512seedlengthwritebodyDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.lengthWriteCoreImage.length) = some checkedSHA512SeedLengthWriteBodyStarts := by
  decide +kernel

theorem sha512seedlengthwritebodyDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512SeedLengthWriteBodyStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.lengthWriteCoreImage) s off := by
  exact sha512seedlengthwritebodyDecodePart0 s profile off h

#print axioms sha512seedlengthwritebodyDecodeStartsComplete
#print axioms sha512seedlengthwritebodyDecodeAtStarts

end Crypto.RISCV64.SailPort
