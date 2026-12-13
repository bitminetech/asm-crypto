import Models.HMACEntryProfiles
import Proofs.HMACSHA256.ARM64Code
import Proofs.HMACSHA256.X86Code
import Proofs.HMACSHA256.RISCV64Code
import Proofs.HMACSHA256.LinkedCalls

namespace Crypto.HMACSHA256.EntryProfile

theorem arm_callees :
    arm64CallTarget ARM64.entry armKeyCall = some ARM64.key.offset ∧
    arm64CallTarget ARM64.entry armFinishCall = some ARM64.finish.offset := by
  decide +kernel

theorem x86_callees :
    x86CallTarget X86_64.entry x86KeyCall = some X86_64.key.offset ∧
    x86CallTarget X86_64.entry x86FinishCall = some X86_64.finish.offset := by
  decide +kernel

theorem riscv_callees :
    rv64CallTarget RISCV64.entry riscvKeyCall = some RISCV64.key.offset ∧
    rv64CallTarget RISCV64.entry riscvFinishCall = some RISCV64.finish.offset := by
  decide +kernel

theorem arm_shared_sha (os : KeyProfile.System) (fast : Bool) :
    ARM64.key.offset + KeyProfile.armSHAOffset os fast =
      ARM64.finish.offset + FinishProfile.armSHAOffset os fast := by
  cases os <;> cases fast <;> decide +kernel

theorem x86_shared_sha (os : KeyProfile.System) (fast : Bool) :
    X86_64.key.offset + KeyProfile.x86SHAOffset os fast =
      X86_64.finish.offset + FinishProfile.x86SHAOffset os fast := by
  cases os <;> cases fast <;> decide +kernel

theorem riscv_shared_sha :
    RISCV64.key.offset + KeyProfile.riscvSHAOffset =
      RISCV64.finish.offset + FinishProfile.riscvSHAOffset := by
  decide +kernel

end Crypto.HMACSHA256.EntryProfile
