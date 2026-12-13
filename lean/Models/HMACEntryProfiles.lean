import Models.HMACFinishProfiles

namespace Crypto.HMACSHA256.EntryProfile

/-- The public routine's two internal branches have the same linked
displacements in the scalar and accelerated libraries on every OS. -/
def armKeyCall : Nat := 0x50
def armFinishCall : Nat := 0x10c
def x86KeyCall : Nat := 0x40
def x86FinishCall : Nat := 0xf6
def riscvKeyCall : Nat := 0x42
def riscvFinishCall : Nat := 0x10c

/-- Sail fetches a full word at C.JR. These are the first two bytes of
the adjacent crypto_hkdf_extract in the linked Linux RV64 library. -/
def riscvReturnFetchSuffix : Array UInt8 := #[0x41, 0x11]

end Crypto.HMACSHA256.EntryProfile
