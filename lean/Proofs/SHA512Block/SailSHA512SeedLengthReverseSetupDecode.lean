import Proofs.SHA512Block.SailSHA512SeedLengthReverseSetupDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512SeedLengthReverseSetupStarts : List Nat := sha512seedlengthreversesetupDecodeStarts0

theorem sha512seedlengthreversesetupDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.lengthReverseSetupImage.length) = some checkedSHA512SeedLengthReverseSetupStarts := by
  decide +kernel

theorem sha512seedlengthreversesetupDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512SeedLengthReverseSetupStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.lengthReverseSetupImage) s off := by
  exact sha512seedlengthreversesetupDecodePart0 s profile off h

#print axioms sha512seedlengthreversesetupDecodeStartsComplete
#print axioms sha512seedlengthreversesetupDecodeAtStarts

end Crypto.RISCV64.SailPort
