import Models.HKDFSHA256Image
import Models.HMACFinishProfiles

namespace Crypto.HKDFSHA256.ExpandProfile

def armKeyCall : Nat := 0x78
def armFinishCall : Nat := 0x18c

def x86KeyCall : Nat := 0x69
def x86FinishCall : Nat := 0x194

def riscvKeyCall : Nat := 0x62
def riscvFinishCall : Nat := 0x17e

/-- RV64 Sail's full instruction fetch at C.JR overlaps the following NOP. -/
def riscvReturnFetchSuffix : Array UInt8 := #[0x13, 0x00]


/-- The two direct calls share a single linked SHA-256 body for every selected profile. -/
theorem armSharedSHA (os : Crypto.HMACSHA256.KeyProfile.System) (accelerated : Bool) :
    Crypto.HMACSHA256.ARM64.key.offset + Crypto.HMACSHA256.KeyProfile.armSHAOffset os accelerated =
      Crypto.HMACSHA256.ARM64.finish.offset + Crypto.HMACSHA256.FinishProfile.armSHAOffset os accelerated := by
  cases os <;> cases accelerated <;> decide +kernel

theorem x86SharedSHA (os : Crypto.HMACSHA256.KeyProfile.System) (accelerated : Bool) :
    Crypto.HMACSHA256.X86_64.key.offset + Crypto.HMACSHA256.KeyProfile.x86SHAOffset os accelerated =
      Crypto.HMACSHA256.X86_64.finish.offset + Crypto.HMACSHA256.FinishProfile.x86SHAOffset os accelerated := by
  cases os <;> cases accelerated <;> decide +kernel

theorem riscvSharedSHA :
    Crypto.HMACSHA256.RISCV64.key.offset + Crypto.HMACSHA256.KeyProfile.riscvSHAOffset =
      Crypto.HMACSHA256.RISCV64.finish.offset + Crypto.HMACSHA256.FinishProfile.riscvSHAOffset := by
  decide +kernel

end Crypto.HKDFSHA256.ExpandProfile
