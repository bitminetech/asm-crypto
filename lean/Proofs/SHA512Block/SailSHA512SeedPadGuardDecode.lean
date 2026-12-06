import Proofs.SHA512Block.SailSHA512SeedPadGuardDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512SeedPadGuardStarts : List Nat := sha512seedpadguardDecodeStarts0

theorem sha512seedpadguardDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.seedPadGuardImage.length) = some checkedSHA512SeedPadGuardStarts := by
  decide +kernel

theorem sha512seedpadguardDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512SeedPadGuardStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.seedPadGuardImage) s off := by
  exact sha512seedpadguardDecodePart0 s profile off h

#print axioms sha512seedpadguardDecodeStartsComplete
#print axioms sha512seedpadguardDecodeAtStarts

end Crypto.RISCV64.SailPort
