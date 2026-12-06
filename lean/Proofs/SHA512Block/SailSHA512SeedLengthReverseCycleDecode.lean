import Proofs.SHA512Block.SailSHA512SeedLengthReverseCycleDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512SeedLengthReverseCycleStarts : List Nat := sha512seedlengthreversecycleDecodeStarts0

theorem sha512seedlengthreversecycleDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.lengthReverseCycleImage.length) = some checkedSHA512SeedLengthReverseCycleStarts := by
  decide +kernel

theorem sha512seedlengthreversecycleDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512SeedLengthReverseCycleStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.lengthReverseCycleImage) s off := by
  exact sha512seedlengthreversecycleDecodePart0 s profile off h

#print axioms sha512seedlengthreversecycleDecodeStartsComplete
#print axioms sha512seedlengthreversecycleDecodeAtStarts

end Crypto.RISCV64.SailPort
