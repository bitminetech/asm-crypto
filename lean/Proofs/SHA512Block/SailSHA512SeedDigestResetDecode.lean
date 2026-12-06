import Proofs.SHA512Block.SailSHA512SeedDigestResetDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512SeedDigestResetStarts : List Nat := sha512seeddigestresetDecodeStarts0

theorem sha512seeddigestresetDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.digestResetImage.length) = some checkedSHA512SeedDigestResetStarts := by
  decide +kernel

theorem sha512seeddigestresetDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512SeedDigestResetStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.digestResetImage) s off := by
  exact sha512seeddigestresetDecodePart0 s profile off h

#print axioms sha512seeddigestresetDecodeStartsComplete
#print axioms sha512seeddigestresetDecodeAtStarts

end Crypto.RISCV64.SailPort
