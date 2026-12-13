import Models.HMACKeyProfiles
import Proofs.HMACSHA256.ARM64Code
import Proofs.HMACSHA256.X86Code
import Proofs.HMACSHA256.LinkedCalls

namespace Crypto.HMACSHA256.KeyProfile

theorem arm_call_target (os : System) (accelerated : Bool) :
    arm64CallTarget (armKey os accelerated) 0x74 = some (armSHAOffset os accelerated) := by
  cases os <;> cases accelerated <;> decide +kernel

theorem x86_call_target (os : System) (accelerated : Bool) :
    x86CallTarget (x86Key os accelerated) 0x3f = some (x86SHAOffset os accelerated) := by
  cases os <;> cases accelerated <;> decide +kernel

theorem riscv_call_target :
    rv64CallTarget ⟨0, RISCV64.key.image⟩ 0x86 = some riscvSHAOffset := by decide +kernel

theorem arm_scalar_linux_image : (armKey .linux false).image = ARM64.key.image := by
  decide +kernel

theorem x86_scalar_linux_image : (x86Key .linux false).image = X86_64.key.image := by
  decide +kernel

end Crypto.HMACSHA256.KeyProfile
