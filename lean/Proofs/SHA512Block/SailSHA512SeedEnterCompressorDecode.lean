import Proofs.SHA512Block.SailSHA512SeedEnterCompressorDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512SeedEnterCompressorStarts : List Nat := sha512seedentercompressorDecodeStarts0

theorem sha512seedentercompressorDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.enterSeedCompressorImage.length) = some checkedSHA512SeedEnterCompressorStarts := by
  decide +kernel

theorem sha512seedentercompressorDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512SeedEnterCompressorStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.enterSeedCompressorImage) s off := by
  exact sha512seedentercompressorDecodePart0 s profile off h

#print axioms sha512seedentercompressorDecodeStartsComplete
#print axioms sha512seedentercompressorDecodeAtStarts

end Crypto.RISCV64.SailPort
