import Proofs.SHA512Block.SailSHA512SeedDigestByteDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512SeedDigestByteStarts : List Nat := sha512seeddigestbyteDecodeStarts0

theorem sha512seeddigestbyteDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.digestByteImage.length) = some checkedSHA512SeedDigestByteStarts := by
  decide +kernel

theorem sha512seeddigestbyteDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512SeedDigestByteStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.digestByteImage) s off := by
  exact sha512seeddigestbyteDecodePart0 s profile off h

#print axioms sha512seeddigestbyteDecodeStartsComplete
#print axioms sha512seeddigestbyteDecodeAtStarts

end Crypto.RISCV64.SailPort
