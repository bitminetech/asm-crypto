import Proofs.SHA512Block.SailSHA512SeedCopyGuardDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA512SeedCopyGuardStarts : List Nat := sha512seedcopyguardDecodeStarts0

theorem sha512seedcopyguardDecodeStartsComplete : some (List.range Crypto.SHA512Block.RISCV64.seedCopyGuardImage.length) = some checkedSHA512SeedCopyGuardStarts := by
  decide +kernel

theorem sha512seedcopyguardDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA512SeedCopyGuardStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.SHA512Block.RISCV64.seedCopyGuardImage) s off := by
  exact sha512seedcopyguardDecodePart0 s profile off h

#print axioms sha512seedcopyguardDecodeStartsComplete
#print axioms sha512seedcopyguardDecodeAtStarts

end Crypto.RISCV64.SailPort
