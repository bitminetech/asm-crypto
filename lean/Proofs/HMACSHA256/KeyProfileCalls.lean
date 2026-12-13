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

theorem arm_key_layout (os : System) (accelerated : Bool) :
    checkedLayout (armKey os accelerated) (ARM64.decodeSite (armKey os accelerated))
      [(0x74, armSHAOffset os accelerated)] 0x90 = true := by
  cases os <;> cases accelerated <;> decide +kernel

theorem x86_key_layout (os : System) (accelerated : Bool) :
    checkedLayout (x86Key os accelerated) (X86_64.decodeSite (x86Key os accelerated))
      [(0x3f, x86SHAOffset os accelerated)] 0x52 = true := by
  cases os <;> cases accelerated <;> decide +kernel

theorem arm_local_decode (os : System) (accelerated : Bool) (offset : Fin 148)
    (aligned : offset.val % 4 = 0) (localSite : offset.val ≠ 0x74) :
    ARM64.decodeAt (armKey os accelerated) offset.val = ARM64.decodeAt ARM64.key offset.val := by
  have all : ∀ i : Fin 148, i.val % 4 = 0 → i.val ≠ 0x74 →
      ARM64.decodeAt (armKey os accelerated) i.val = ARM64.decodeAt ARM64.key i.val := by
    cases os <;> cases accelerated <;> decide +kernel
  exact all offset aligned localSite

end Crypto.HMACSHA256.KeyProfile
